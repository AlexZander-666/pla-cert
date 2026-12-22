# PLA-CERT — machine-checked optimality certificates for piecewise-linear approximation

Minimum-segment piecewise-linear approximation, with vertices restricted to
input samples and a vertical tolerance.

## Problem

Given strictly increasing rational `x_0 < ⋯ < x_{n-1}`, samples `y_i ∈ ℚ`, and
tolerance `ε ≥ 0`: a chord `i → j` is feasible when it stays within vertical
distance `ε` of every sample between `i` and `j`. A feasible approximation is
`0 = v_0 < ⋯ < v_m = n-1` with every consecutive chord feasible. Minimize `m`.

A **certificate** is `(vertices, labels)` where `vertices` is a feasible
`k`-segment approximation and the integer labels satisfy `d_0 = 0`,
`d_{n-1} = k`, and `d_j ≤ d_i + 1` for every feasible segment `i → j`.

## Lean 4 results (`lean/PlaCert/`)

| Theorem | Statement |
| --- | --- |
| `approxEquivDagPath` | `Approx x y ε n m ≃ DagPath (Feas …) n m`, same `m` |
| `certificate_sound` | labels + `d (n−1) = k` ⇒ every feasible approximation has `≥ k` segments |
| `isOpt_of_isCertificate` | a `k`-segment witness + certificate with `d (n−1) = k` ⇒ `IsOpt … k` |
| `certificate_exists` | under well-formedness, every optimal `k` admits a distance-potential certificate |
| `isOpt_iff_cert_and_approx` | `IsOpt … k ↔ certificate with d (n−1)=k ∧ witness with k segments` |
| `abs_interp_sub_le_iff` | pointwise algebra: chord within ε of sample k iff the chord slope lies between the two bounds from k |
| `feas_iff_slope_bounds` | feasible segment iff its slope lies in every bound interval from `i < k ≤ j` |
| `feas_iff_sup'_inf'` | same, phrased as running maximum of lower bounds / minimum of upper bounds |
| `ex_isOpt` | worked example: 4 samples, `ε = 0`, minimum is `2` |
| `gr_greedy_fails` | greedy "take the farthest feasible next vertex" is not optimal: 5 samples, `ε = 1`, optimum `2`, farthest first step `0 → 2`, yet no optimal 2-segment approximation starts at `2` |
| `checkCert_sound` | computable checker (`PlaCert/Check.lean`): `checkCert I C = true` ⇒ `IsOpt` for the induced instance |
| `checkCert_complete` | under well-formedness, every optimal `k` has a certificate accepted by `checkCert` |
| `isOpt_iff_checkCert` | `IsOpt … k ↔ ∃ C, checkCert I C = true ∧ C.k = k` |
| `dp_isOpt` | computable DP (`PlaCert/Solver.lean`): `dp I hx hε` at `n−1` is optimal |
| `dp_eq_dist` | the computable DP equals the `Nat.find` distance of `Complete.lean` |
| `exists_chain_dp` | every sample has a feasible chain of length `dp` |
| `dpCert_spec` | the certificate built from the DP is accepted by `checkCert` and has objective `dp … (n−1)` |

Toolchain pinned to `leanprover/lean4:v4.33.1` (`lean/lean-toolchain`); mathlib
rev `0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lake-manifest.json`).
No `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`. `#print axioms` lists only `propext`, `Classical.choice`,
`Quot.sound` (`runs/axioms.txt`, 32 declarations; the completeness check
asserts the declaration set matches `scripts/Axioms.lean`).

A computable checker is provided on the Lean side: `lean/PlaCert/Check.lean`
defines `Instance n` (samples on `Fin n`), `FeasFin`, `Cert`, `CertOk` and
`checkCert : Bool`; `checkCert_sound` and `checkCert_complete` show that
acceptance is equivalent to optimality, and `CheckExamples.lean` evaluates the
checker on the four-point example (`true`) and on a one-segment bad certificate
(`false`). `lean/PlaCert/Solver.lean` adds a computable DP distance `dp`
(bottom-up minimum over feasible predecessors, well-founded on the index) and
proves `dp_isOpt` (the value at `n−1` is optimal) and `dp_eq_dist` (it equals
the `Nat.find` distance); `SolverExamples.lean` evaluates it on the four-point
example (`1`, `2`). `dpCert` packages a DP-length chain (witness extracted by
`Classical.choice`) into a `Cert`; `dpCert_spec` proves the result is accepted
by `checkCert` with `k = dp … (n−1)` — the verified solver end to end. This is
v1.1.0 work (v1.0.0 remains the previous release at tag `v1.0.0`).

## Executable tooling (`scripts/`)

- `pla_solver.py --instance I --out C` — exact `Fraction` solver; O(n²) integer
  slope-interval feasibility scan + forward DP; emits a `pla-cert-v1`
  certificate. Refuses duplicate JSON keys, `NaN`/`Infinity`, malformed input.
- `check_certificate.py --instance I --certificate C` — separate,
  independently implemented checker (no import from the solver); exit `0` =
  accept, `1` = reject; JSON report on stdout, verdict on stderr. On a read or
  parse failure the report has `stage: "input_parse"`; a mathematical rejection
  has `stage: "validation"`. `--direct` uses the literal O(n³) chord evaluation.
- `crosscheck_methods.py` — 2000 random instances: interval feasibility (solver
  and checker implementations) vs the direct O(n³) definition, plus fixed edge
  cases (three edge-set views and expected optima); `runs/crosscheck_methods.json`.
- `brute_force.py` — 300 seeded random instances (`n ≤ 8`), exhaustive
  enumeration and counting DP over a division-free independent geometry
  predicate, vs the solver and checker; all agree (`runs/brute_force.json`).
- `negative_tests.py` — 21 corrupted certificates/instances (including two
  large-instance corruptions), 8 raw-bytes CLI regression cases (7 reject, 1
  accept: 7 checker cases checking exit code, message, JSON `stage` and `ok`;
  1 solver case checking exit code and message) and 10 harness self-tests (9
  fault probes + 1 good control); all handled as specified
  (`runs/negative_tests.json`).
- `benchmark.py` — deterministic instances up to `n = 4000`; asserts the
  sawtooth closed-form optimum (`runs/benchmark.json`; see `reports/SCALE.md`).
- `check_reports.py` — asserts the SCALE benchmark table and the VERIFICATION
  headline (instance `n`, solve and check times) agree with
  `runs/benchmark.json` to 4 decimal places; with `--latest` compares a fresh
  run's row names and order, `n`, `objective`, `expected_objective`,
  `formula_ok`, `feasible_segments`, `checker_ok`, and top-level `sizes` and
  `passed` (machine metadata and timings are excluded by design); `--selftest`
  runs 31 comparison/parse cases (fault injections + controls) against the
  checker itself, including explicit `--latest` null/array/number and duplicate
  JSON object keys.
- `check_axioms.sh` — `lake build`, forbidden-construct grep, axiom whitelist
  with uniqueness/completeness of the declaration set.
- `tests/run_all.sh` — runs all of the above end to end.

## Reproduce

From the project root (the directory containing this README):

```bash
# one-time dependency preparation (needs network; pinned by lake-manifest.json)
(cd lean && lake exe cache get)

bash tests/run_all.sh
```

Note: `run_all.sh` regenerates files under `runs/` and therefore overwrites the
frozen experiment records; verify the MANIFEST hashes of the frozen tree first
and run the reproduction on a copy if you want to keep them.

Expected: 9/9 test cases ACCEPT (including `large_1000_sawtooth`, `k = 19`,
49,509 feasible segments), 2000/2000 cross-check agree, 300/300 brute-force
agree, 21 math negative cases + 8 CLI regression cases + 10 harness self-tests PASS, benchmark up to `n = 4000` passes (sawtooth
closed form checked), `lake build` 8717 jobs succeeds, axiom whitelist OK.

Requirements: Python 3.12 (stdlib only), Lean via `elan` (toolchain fetched per
`lean/lean-toolchain`), network access for the first dependency fetch. The
clean-build test and its logs are in `reports/CLEAN_BUILD_20261222.md`.

## Layout

```
lean/            Lake project (PlaCert.lean, PlaCert/{Basic,Slope,Cert,Complete,Check,CheckExamples,Solver,SolverExamples,Examples,ExamplesGreedy}.lean)
scripts/         solver, checker, crosscheck, brute-force, benchmark, negative tests, axiom check
tests/cases/     9 hand-written instances (single point, 2-point, collinear, zigzag, tolerances,
                 rationals, large 1000-point sawtooth)
tests/run_all.sh end-to-end verification
runs/            generated certificates, reports, axioms log, cross-check/benchmark results
reports/         SPEC.md, NOVELTY_AUDIT.md, SCALE.md, CLEAN_BUILD_20261222.md,
                 VERIFICATION_20261222.md
```

## Provenance and prior art

Novelty/prior-art searches (Mathlib, arXiv, OpenAlex, GitHub repository search,
Isabelle AFP index; dates, queries, counts and limits) are recorded in
`reports/NOVELTY_AUDIT.md`. The underlying combinatorial problem and the
shortest-path potential argument are classical; the contribution is the
machine-checked development and the executable toolchain above.

Attribution: Bowen Zuo / blackwhitez246@gmail.com.
AI assistance: "由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作".
See `PROVENANCE.md`.
