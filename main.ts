// Nonogram solver — Node 22, standard library only, no network, no clock.
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR) for ids i001..i010
// and writes /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR).
// Cells: 0 = unknown, 1 = filled, 2 = empty.
// Method: exact DP line solving (forward/backward reachability) with
// worklist constraint propagation, plus deterministic depth-first search
// with a change trail (undo instead of grid copies). All budgets are work
// counters, never wall-clock reads, so two runs are byte-identical.

import * as fs from 'node:fs';
import * as path from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';

// ---------------------------------------------------------------- parsing
function parsePuzzle(text: string): { w: number; h: number; rows: number[][]; cols: number[][] } {
  const lines = text.split('\n').map((l) => l.trim());
  while (lines.length > 0 && lines[lines.length - 1] === '') lines.pop();
  const head = lines[0].split(/\s+/).map(Number);
  const w = head[0];
  const h = head[1];
  const clue = (s: string): number[] => {
    if (s === '' || s === '0') return [];
    return s.split(/\s+/).map(Number).filter((n) => n > 0);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r] ?? ''));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c] ?? ''));
  return { w, h, rows, cols };
}

// ------------------------------------------------------------ line solver
// Reusable DP scratch buffers: index i*(MAXK+1)+j.
const MAXN = 128;
const MAXK = 128;
const STRIDE = MAXK + 1;
const sA = new Uint8Array((MAXN + 1) * STRIDE);
const sA2 = new Uint8Array((MAXN + 1) * STRIDE);
const sB = new Uint8Array((MAXN + 1) * STRIDE);
const sB2 = new Uint8Array((MAXN + 1) * STRIDE);

// Global work budget shared by all puzzles in one run. The whole set has a
// 60 s wall budget and must never read the wall clock (determinism), so the
// budget is a count of line solves. At ~10 us per solve, 4M solves is ~40 s.
let globalLineSolves = 0;
const GLOBAL_WORK_LIMIT = 2000000;

const sBad = new Int32Array(MAXN + 1);
const sDiff = new Int32Array(MAXN + 1);

// Solve one line in place. changedOut receives the line-local indices that
// changed. Returns false when the line has no valid completion.
// Uses prefix sums so a block's fillability is an O(1) check.
function solveLine(cells: Uint8Array, clues: number[], changedOut: number[]): boolean {
  const n = cells.length;
  const k = clues.length;
  const at = (buf: Uint8Array, i: number, j: number): number => buf[i * STRIDE + j];
  const set = (buf: Uint8Array, i: number, j: number, v: number): void => { buf[i * STRIDE + j] = v; };
  sBad[0] = 0;
  for (let i = 0; i < n; i++) sBad[i + 1] = sBad[i] + (cells[i] === 2 ? 1 : 0);
  const fillable = (s: number, len: number): boolean => sBad[s + len] - sBad[s] === 0;

  set(sA2, 0, 0, 1);
  set(sA, 0, 0, 1);
  for (let j = 1; j <= k; j++) { set(sA2, 0, j, 0); set(sA, 0, j, 0); }
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let a2 = 0;
      if (cells[i - 1] !== 1 && at(sA, i - 1, j)) a2 = 1;
      set(sA2, i, j, a2);
      let a = a2;
      if (j >= 1) {
        const b = clues[j - 1];
        if (i >= b && at(sA2, i - b, j - 1) && fillable(i - b, b)) a = 1;
      }
      set(sA, i, j, a);
    }
  }
  if (!at(sA, n, k)) return false;

  set(sB2, n, k, 1);
  set(sB, n, k, 1);
  for (let j = 0; j < k; j++) { set(sB2, n, j, 0); set(sB, n, j, 0); }
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let b2 = 0;
      if (cells[i] !== 1 && at(sB, i + 1, j)) b2 = 1;
      set(sB2, i, j, b2);
      let b = b2;
      if (j < k) {
        const bl = clues[j];
        if (i + bl <= n && at(sB2, i + bl, j + 1) && fillable(i, bl)) b = 1;
      }
      set(sB, i, j, b);
    }
  }

  // Cells that can be filled: mark every valid block placement with a
  // difference array, then prefix-sum it.
  for (let i = 0; i <= n; i++) sDiff[i] = 0;
  for (let j = 0; j < k; j++) {
    const bl = clues[j];
    for (let s = 0; s + bl <= n; s++) {
      if (at(sA2, s, j) && at(sB2, s + bl, j + 1) && fillable(s, bl)) {
        sDiff[s]++;
        sDiff[s + bl]--;
      }
    }
  }
  let cover = 0;
  for (let i = 0; i < n; i++) {
    cover += sDiff[i];
    const canFillCell = cover > 0;
    if (cells[i] !== 0) continue;
    let ce = false;
    if (cells[i] !== 1) {
      for (let j = 0; j <= k; j++) {
        if (at(sA, i, j) && at(sB, i + 1, j)) { ce = true; break; }
      }
    }
    const cf = canFillCell;
    if (!ce && !cf) return false;
    if (ce && !cf) { cells[i] = 2; changedOut.push(i); }
    else if (cf && !ce) { cells[i] = 1; changedOut.push(i); }
  }
  return true;
}

// ---------------------------------------------------------- propagation
interface Ctx {
  grid: Uint8Array;
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  trail: number[];
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
  colBuf: Uint8Array;
  changed: number[];
  lineSolves: number;
  workLimit: number;
  incomplete: boolean;
}

function markDirty(ctx: Ctx, idx: number): void {
  ctx.rowDirty[Math.floor(idx / ctx.w)] = 1;
  ctx.colDirty[idx % ctx.w] = 1;
}

// Propagate until fixpoint using the dirty worklists. Returns false on
// contradiction. Cells newly decided are appended to ctx.trail.
function propagate(ctx: Ctx): boolean {
  const { grid, w, h, rows, cols } = ctx;
  for (;;) {
    let anyChange = false;
    for (let r = 0; r < h; r++) {
      if (!ctx.rowDirty[r]) continue;
      ctx.rowDirty[r] = 0;
      if (ctx.lineSolves++ >= ctx.workLimit || globalLineSolves++ >= GLOBAL_WORK_LIMIT) { ctx.incomplete = true; return true; }
      ctx.changed.length = 0;
      const line = grid.subarray(r * w, r * w + w);
      if (!solveLine(line, rows[r], ctx.changed)) return false;
      for (const i of ctx.changed) {
        const idx = r * w + i;
        ctx.trail.push(idx);
        ctx.colDirty[i] = 1;
        anyChange = true;
      }
    }
    for (let c = 0; c < w; c++) {
      if (!ctx.colDirty[c]) continue;
      ctx.colDirty[c] = 0;
      if (ctx.lineSolves++ >= ctx.workLimit || globalLineSolves++ >= GLOBAL_WORK_LIMIT) { ctx.incomplete = true; return true; }
      for (let r = 0; r < h; r++) ctx.colBuf[r] = grid[r * w + c];
      const line = ctx.colBuf.subarray(0, h);
      ctx.changed.length = 0;
      if (!solveLine(line, cols[c], ctx.changed)) return false;
      for (const i of ctx.changed) {
        const idx = i * w + c;
        grid[idx] = line[i];
        ctx.trail.push(idx);
        ctx.rowDirty[i] = 1;
        anyChange = true;
      }
    }
    if (!anyChange) return true;
  }
}

function undoTo(ctx: Ctx, len: number): void {
  for (let t = ctx.trail.length - 1; t >= len; t--) {
    const idx = ctx.trail[t];
    ctx.grid[idx] = 0;
    markDirty(ctx, idx);
  }
  ctx.trail.length = len;
}

function isSolved(grid: Uint8Array): boolean {
  for (let i = 0; i < grid.length; i++) if (grid[i] === 0) return false;
  return true;
}

// --------------------------------------------------------------- search
interface Budget {
  nodes: number;
  limit: number;
  exhausted: boolean;
  probes: number;
  probeLimit: number;
}

function pickCell(ctx: Ctx): number {
  const { grid, w, h } = ctx;
  let bestIdx = -1;
  let bestUnknown = Infinity;
  for (let r = 0; r < h; r++) {
    let unk = 0;
    let first = -1;
    for (let c = 0; c < w; c++) {
      if (grid[r * w + c] === 0) { unk++; if (first < 0) first = r * w + c; }
    }
    if (unk > 0 && unk < bestUnknown) { bestUnknown = unk; bestIdx = first; }
  }
  for (let c = 0; c < w; c++) {
    let unk = 0;
    let first = -1;
    for (let r = 0; r < h; r++) {
      if (grid[r * w + c] === 0) { unk++; if (first < 0) first = r * w + c; }
    }
    if (unk > 0 && unk < bestUnknown) { bestUnknown = unk; bestIdx = first; }
  }
  return bestIdx;
}

// Probe one cell: try val; if it contradicts, the opposite is forced.
// Returns 0 = no force, 1 = forced to filled, 2 = forced to empty, -1 = contradiction.
function probeCell(ctx: Ctx, idx: number, budget: Budget): number {
  const savedLen = ctx.trail.length;
  let forced = 0;
  for (const val of [1, 2]) {
    if (budget.probes >= budget.probeLimit || ctx.incomplete) break;
    budget.probes++;
    ctx.grid[idx] = val;
    ctx.trail.push(idx);
    markDirty(ctx, idx);
    const ok = propagate(ctx);
    // If setting val already solved the puzzle, keep the trial state.
    if (ok && !ctx.incomplete && isSolved(ctx.grid)) return val;
    undoTo(ctx, savedLen);
    if (!ok) { forced = val === 1 ? 2 : 1; break; }
  }
  return forced;
}

// One probing round over unknown cells, most-constrained lines first.
// Returns the number of cells forced.
function probeRound(ctx: Ctx, budget: Budget): number {
  const { grid, w, h } = ctx;
  // Order unknown cells by the smaller of their row/column unknown counts.
  const cells: number[] = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] === 0) cells.push(i);
  const rowUnk = new Uint8Array(h);
  const colUnk = new Uint8Array(w);
  for (const idx of cells) { rowUnk[Math.floor(idx / w)]++; colUnk[idx % w]++; }
  cells.sort((a, b) => {
    const ka = Math.min(rowUnk[Math.floor(a / w)], colUnk[a % w]);
    const kb = Math.min(rowUnk[Math.floor(b / w)], colUnk[b % w]);
    return ka - kb || a - b;
  });
  let forcedCount = 0;
  for (const idx of cells) {
    if (grid[idx] !== 0) continue;
    if (budget.probes >= budget.probeLimit || ctx.incomplete) break;
    const forced = probeCell(ctx, idx, budget);
    if (forced === -1) return -1;
    if (forced === 1 || forced === 2) {
      grid[idx] = forced;
      ctx.trail.push(idx);
      markDirty(ctx, idx);
      forcedCount++;
      if (!propagate(ctx)) return -1;
      if (isSolved(grid)) return forcedCount;
    }
  }
  return forcedCount;
}

interface Frame {
  savedLen: number;
  alternatives: { idx: number; val: number }[][];
  nextAlt: number;
}

// Enumerate all full assignments of a line consistent with its clues and
// known cells. Returns null when more than `cap` placements exist or the
// search exceeds `stepBudget` steps. Each placement gives 1/2 for every
// cell of the line.
function enumeratePlacements(
  cells: Uint8Array, clues: number[], cap: number, stepBudget: number,
): Uint8Array[] | null {
  const n = cells.length;
  const k = clues.length;
  const out: Uint8Array[] = [];
  const placement = new Uint8Array(n).fill(2);
  const suffixMin = new Array<number>(k + 1).fill(0);
  for (let j = k - 1; j >= 0; j--) {
    suffixMin[j] = suffixMin[j + 1] + clues[j] + (j < k - 1 ? 1 : 0);
  }
  let steps = 0;
  const rec = (j: number, start: number): boolean => {
    if (out.length >= cap) return true;
    if (++steps > stepBudget) return false;
    if (j === k) {
      for (let t = start; t < n; t++) if (cells[t] === 1) return true;
      out.push(placement.slice());
      return true;
    }
    const bl = clues[j];
    for (let s = start; s + suffixMin[j] <= n; s++) {
      let ok = true;
      for (let t = start; t < s; t++) {
        if (cells[t] === 1) { ok = false; break; }
      }
      if (!ok) break;
      for (let t = s; t < s + bl; t++) {
        if (cells[t] === 2) { ok = false; break; }
      }
      if (!ok) continue;
      if (j < k - 1 && s + bl < n && cells[s + bl] === 1) continue;
      for (let t = s; t < s + bl; t++) placement[t] = 1;
      if (!rec(j + 1, s + bl + 1)) return false;
      for (let t = s; t < s + bl; t++) placement[t] = 2;
      if (out.length >= cap) return true;
    }
    return true;
  };
  if (!rec(0, 0)) return null;
  // The enumeration stopped early once `cap` placements were found, so a
  // list of exactly `cap` entries is truncated and must not be treated as
  // the complete set of alternatives (branching over it would prune the
  // true solution). Signal "too many" so the caller falls back.
  if (out.length >= cap) return null;
  return out;
}

// Pick the branching move: the row or column with the fewest unknown cells.
// If it has few valid placements, branch over them (each fixes a whole line);
// otherwise fall back to branching on a single cell of that line.
function makeBranch(ctx: Ctx): Frame | null {
  const { grid, w, h, rows, cols } = ctx;
  let bestKind = 0; // 0 = row, 1 = col
  let bestIdx = -1;
  let bestUnknown = Infinity;
  for (let r = 0; r < h; r++) {
    let unk = 0;
    for (let c = 0; c < w; c++) if (grid[r * w + c] === 0) unk++;
    if (unk > 0 && unk < bestUnknown) { bestUnknown = unk; bestKind = 0; bestIdx = r; }
  }
  for (let c = 0; c < w; c++) {
    let unk = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === 0) unk++;
    if (unk > 0 && unk < bestUnknown) { bestUnknown = unk; bestKind = 1; bestIdx = c; }
  }
  if (bestIdx < 0) return null;
  // Gather the line's cells.
  const lineCells = new Uint8Array(bestKind === 0 ? w : h);
  const clues = bestKind === 0 ? rows[bestIdx] : cols[bestIdx];
  if (bestKind === 0) {
    for (let c = 0; c < w; c++) lineCells[c] = grid[bestIdx * w + c];
  } else {
    for (let r = 0; r < h; r++) lineCells[r] = grid[r * w + bestIdx];
  }
  const placements = enumeratePlacements(lineCells, clues, 33, 5000);
  if (placements && placements.length >= 1) {
    // Order placements by agreement with the per-cell majority: the
    // placement whose filled cells match what most placements agree on is
    // tried first, so wrong subtrees are explored as little as possible.
    const fillCount = new Int32Array(lineCells.length);
    for (const p of placements) {
      for (let i = 0; i < lineCells.length; i++) {
        if (lineCells[i] === 0 && p[i] === 1) fillCount[i]++;
      }
    }
    const scored = placements.map((p) => {
      let score = 0;
      for (let i = 0; i < lineCells.length; i++) {
        if (lineCells[i] !== 0) continue;
        score += p[i] === 1 ? fillCount[i] : placements.length - fillCount[i];
      }
      return { p, score };
    });
    scored.sort((a, b) => b.score - a.score);
    const alternatives: { idx: number; val: number }[][] = [];
    for (const { p } of scored) {
      const alt: { idx: number; val: number }[] = [];
      for (let i = 0; i < lineCells.length; i++) {
        if (lineCells[i] !== 0) continue;
        const gidx = bestKind === 0 ? bestIdx * w + i : i * w + bestIdx;
        alt.push({ idx: gidx, val: p[i] });
      }
      alternatives.push(alt);
    }
    return { savedLen: ctx.trail.length, alternatives, nextAlt: 0 };
  }
  // Fall back to a single cell of that line.
  let cell = -1;
  if (bestKind === 0) {
    for (let c = 0; c < w; c++) {
      if (grid[bestIdx * w + c] === 0) { cell = bestIdx * w + c; break; }
    }
  } else {
    for (let r = 0; r < h; r++) {
      if (grid[r * w + bestIdx] === 0) { cell = r * w + bestIdx; break; }
    }
  }
  if (cell < 0) return null;
  return {
    savedLen: ctx.trail.length,
    alternatives: [[{ idx: cell, val: 1 }], [{ idx: cell, val: 2 }]],
    nextAlt: 0,
  };
}

function applyAlternative(ctx: Ctx, frame: Frame, altIdx: number): void {
  for (const { idx, val } of frame.alternatives[altIdx]) {
    ctx.grid[idx] = val;
    ctx.trail.push(idx);
    markDirty(ctx, idx);
  }
}

// Iterative depth-first search with an explicit stack (no recursion, so no
// call-stack limit). Returns true when the grid is solved.
function dfs(ctx: Ctx, budget: Budget): boolean {
  const stack: Frame[] = [];
  for (;;) {
    if (propagate(ctx)) {
      if (ctx.incomplete) { budget.exhausted = true; return false; }
      if (isSolved(ctx.grid)) return true;
      if (budget.nodes >= budget.limit) { budget.exhausted = true; return false; }
      budget.nodes++;
      const frame = makeBranch(ctx);
      if (!frame) return true;
      applyAlternative(ctx, frame, 0);
      frame.nextAlt = 1;
      stack.push(frame);
      continue;
    }
    // Contradiction: backtrack to the most recent untried alternative.
    for (;;) {
      if (stack.length === 0) return false;
      const frame = stack[stack.length - 1];
      undoTo(ctx, frame.savedLen);
      if (frame.nextAlt < frame.alternatives.length) {
        applyAlternative(ctx, frame, frame.nextAlt);
        frame.nextAlt++;
        break;
      }
      stack.pop();
    }
  }
}

// ------------------------------------------------------------ one puzzle
function solvePuzzle(w: number, h: number, rows: number[][], cols: number[][]): Uint8Array {
  const grid = new Uint8Array(w * h);
  const ctx: Ctx = {
    grid,
    w,
    h,
    rows,
    cols,
    trail: [],
    rowDirty: new Uint8Array(h).fill(1),
    colDirty: new Uint8Array(w).fill(1),
    colBuf: new Uint8Array(Math.max(w, h)),
    changed: [],
    lineSolves: 0,
    // Per-puzzle cap (the global cap is the real backstop). Sized so the
    // whole set stays well inside the 60 s wall budget.
    workLimit: (w * h) <= 900 ? 300000 : (w * h) <= 2500 ? 800000 : 100000,
    incomplete: false,
  };
  const cells = w * h;
  const limit = cells <= 900 ? 20000 : cells <= 2500 ? 60000 : 150000;
  const probeLimit = cells <= 900 ? 500 : cells <= 2500 ? 12000 : 3000;
  const budget: Budget = { nodes: 0, limit, exhausted: false, probes: 0, probeLimit };
  if (!propagate(ctx)) return grid; // no solution (should not happen)
  // Probing rounds: fix cells whose one value contradicts, then search.
  for (let round = 0; round < 10; round++) {
    if (isSolved(grid) || ctx.incomplete) break;
    const forced = probeRound(ctx, budget);
    if (process.env.NONO_DEBUG) {
      let det = 0;
      for (let i = 0; i < grid.length; i++) if (grid[i] !== 0) det++;
      console.error(`  probe round ${round}: forced=${forced} probes=${budget.probes} lineSolves=${ctx.lineSolves} determined=${det}/${grid.length}`);
    }
    if (forced < 0) return grid; // contradiction in a forced cell (should not happen)
    if (forced === 0) break;
    if (!propagate(ctx)) return grid;
  }
  if (!isSolved(grid) && !ctx.incomplete) dfs(ctx, budget);
  if (process.env.NONO_DEBUG) {
    let determined = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] !== 0) determined++;
    console.error(
      `puzzle ${w}x${h}: nodes=${budget.nodes} probes=${budget.probes} ` +
      `lineSolves=${ctx.lineSolves} solved=${isSolved(grid)} exhausted=${budget.exhausted} incomplete=${ctx.incomplete} determined=${determined}/${grid.length}`,
    );
  }
  return grid;
}

function render(grid: Uint8Array, w: number, h: number): string {
  const out: string[] = [];
  for (let r = 0; r < h; r++) {
    let line = '';
    for (let c = 0; c < w; c++) line += grid[r * w + c] === 1 ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

// ----------------------------------------------------------------- main
function main(): void {
  const ids = fs.readdirSync(IN_DIR)
    .filter((name) => {
      try { return fs.statSync(path.join(IN_DIR, name)).isDirectory(); } catch { return false; }
    })
    .sort();
  for (const id of ids) {
    const text = fs.readFileSync(path.join(IN_DIR, id, 'puzzle.txt'), 'utf8');
    const { w, h, rows, cols } = parsePuzzle(text);
    const grid = solvePuzzle(w, h, rows, cols);
    const outDir = path.join(OUT_DIR, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'solution.txt'), render(grid, w, h), 'utf8');
  }
}

main();
