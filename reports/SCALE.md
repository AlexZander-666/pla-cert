# Exact O(n²) feasibility and scale benchmark

Date: 2026-12-22 UTC.

## Characterisation

For a fixed left endpoint `i`, the chord `i → j` has slope
`s = (y j − y i)/(x j − x i)`. It is feasible iff for every `k` with
`i < k ≤ j`,

    (y k − y i − ε)/(x k − x i) ≤ s ≤ (y k − y i + ε)/(x k − x i).

This is proved in Lean: `PlaCert.feas_iff_slope_bounds` (per-sample form) and
`PlaCert.feas_iff_sup'_inf'` (running-max / running-min form) in
`lean/PlaCert/Slope.lean`. Both depend only on `propext`, `Classical.choice`,
`Quot.sound`.

The scripts therefore scan `j = i+1, …, n−1` once per `i`, maintaining the
running maximum of the lower bounds and the running minimum of the upper
bounds. Once the interval is empty, no later endpoint can be feasible and the
scan stops. All comparisons are exact integer cross-multiplications after
clearing a common denominator (no floating point).

- Solver: `scripts/pla_solver.py` — `feasible_rows_int`, then forward
  relaxation `dist[j] = min(dist[j], dist[i] + 1)` for feasible edges.
- Checker: `scripts/check_certificate.py` — `feasible_pairs_interval`
  (independent implementation in a separate file) checks the label inequality
  on all feasible pairs; `--direct` keeps the literal O(n³) chord-evaluation
  enumeration.

The two scripts have no import between them and no runtime dependency on each
other; each contains its own parsing, feasibility enumeration and validation
logic (the small rational-parsing helpers are necessarily similar).

## Complexity

- Arithmetic operations: O(n²) worst case for both solver and checker interval
  modes (O(n³) for the literal `--direct` checker mode).
- Space: O(n²) in the current implementation (all feasible pairs are
  materialised in a list; the solver keeps one successor list per vertex).
- Arbitrary-precision cost: integers are scaled by a common denominator L of
  all input rationals; bit cost grows with the input numerators/denominators
  and with L. No fixed bound is claimed.

## Evidence

| Check | Result | Artifact |
| --- | --- | --- |
| interval vs direct feasibility, 2000 random instances (n ≤ 12) | 2000/2000 agree | `runs/crosscheck_methods.json` |
| exhaustive enumeration vs DP vs checker, 300 instances (n ≤ 8) | 0 mismatch; division-free independent geometry agrees with solver matrix | `runs/brute_force.json` |
| corrupted certificates / instances | 21 math cases + 8 raw CLI regression cases (7 reject, 1 accept), 10 harness self-tests (9 fault + 1 control) | `runs/negative_tests.json` |
| test cases solved and accepted | 9/9 (incl. `large_1000_sawtooth`, k = 19, 49,509 feasible segments) | `runs/certs/`, `runs/check_*.json` |
| `#print axioms` (19 declarations) | only `propext`, `Classical.choice`, `Quot.sound`; uniqueness/completeness checked | `runs/axioms.txt` |

## Benchmark (`runs/benchmark.json`)

Deterministic instances; wall time on the aarch64 20-core host with system load
fluctuating around 40–60 (shared machine). Times are evidence of scaling, not
a portable performance claim. The machine fields in the JSON are read from
`platform` / `sys.version` at run time (aarch64, 20 logical CPUs, CPython
3.12.3 in the recorded run). The table below is generated from the frozen
`runs/benchmark.json`; `scripts/check_reports.py` asserts agreement to 4
decimal places against that frozen JSON, and `tests/run_all.sh` also runs a
fresh benchmark to `runs/benchmark_latest.json` whose non-timing fields
(objectives, edge counts, formula checks) must match (timings are run-specific).

| instance | n | k | k (closed form) | feasible segments | solve (s) | check (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| all_feasible | 250 | 1 | — | 31,125 | 0.0156 | 0.0226 |
| sawtooth100 | 250 | 5 | 5 | 11,127 | 0.0040 | 0.0071 |
| all_feasible | 500 | 1 | — | 124,750 | 0.0608 | 0.1413 |
| sawtooth100 | 500 | 9 | 9 | 24,754 | 0.0099 | 0.0142 |
| all_feasible | 1000 | 1 | — | 499,500 | 0.1834 | 0.2228 |
| sawtooth100 | 1000 | 19 | 19 | 49,509 | 0.0110 | 0.0170 |
| all_feasible | 2000 | 1 | — | 1,999,000 | 0.6424 | 0.8057 |
| sawtooth100 | 2000 | 39 | 39 | 99,019 | 0.0198 | 0.0348 |
| all_feasible | 4000 | 1 | — | 7,998,000 | 2.5501 | 4.2841 |
| sawtooth100 | 4000 | 79 | 79 | 198,039 | 0.1494 | 0.1247 |

`all_feasible` (`y = 0`, `x = 0..n−1`, `ε = 10^9`) is the worst case for the
scan (the interval never empties, every pair is feasible).

`sawtooth100` is `x_i = i`, `y_i = i mod 100`, `ε = 0`. With
`n = 100·q + r`, `0 ≤ r < 100`, the optimum is

    k = q + [r ≥ 2] + floor((n − 1)/100),

i.e. one segment per full ramp, one per jump, plus one for a trailing partial
ramp that has at least two samples. For example `n = 250 = 100·2 + 50` gives
`k = 2 + 1 + 2 = 5` (path `[0, 99, 100, 199, 200, 249]`), while
`n = 1000 = 100·10` gives `k = 19`. `scripts/benchmark.py` asserts this closed
form for every sawtooth row (`expected_objective`, `formula_ok`).

Reproduce (from the project root):

```bash
python3 scripts/crosscheck_methods.py --trials 2000
python3 scripts/benchmark.py --out runs/benchmark_latest.json   # fresh timings; does not overwrite the frozen JSON
python3 scripts/check_reports.py --latest runs/benchmark_latest.json
python3 scripts/check_reports.py --selftest
```
