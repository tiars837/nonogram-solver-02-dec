# Nonogram Solver — make.fun bounty entry

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tiars837/nonogram-solver-02-dec/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tiars837/nonogram-solver-02-dec/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for the
[make.fun bounty nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202).

## How it works

`main.ts` (Node 22, standard library only) reads each instance's
`puzzle.txt` from `/input/<id>/` and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row).

- **Exact DP line solving**: forward/backward reachability over each row
  and column fixes every cell that is the same in all valid completions.
- **Constraint propagation**: a worklist re-solves only lines touched by a
  new decision, until fixpoint.
- **Probing**: cells whose one value contradicts are fixed to the other.
- **Deterministic search**: depth-first search over single cells with a
  change trail (undo instead of copies). All budgets are work counters,
  never wall-clock reads, so two runs produce byte-identical output.

## Run

```sh
MAKEFUN_INPUT_DIR=./practice/input MAKEFUN_OUTPUT_DIR=./out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
