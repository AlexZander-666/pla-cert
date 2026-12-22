# Exact specification — minimum-segment piecewise-linear approximation certificate

Frozen: 2026-12-22 UTC. This is the specification that `lean/PlaCert/*.lean`
and the Python tooling implement.

## Input

A finite list of samples `(x_i, y_i)`, `i = 0, …, n-1`, with

- `n ≥ 1`,
- `x_0 < x_1 < ⋯ < x_{n-1}` (rationals),
- `y_i ∈ ℚ`,
- tolerance `ε ∈ ℚ`, `ε ≥ 0`.

JSON encoding (`tests/cases/*.json`): `{"n": int, "x": [int | "p/q" | ...],
"y": [...], "eps": int | "p/q"}`, interpreted with `fractions.Fraction`;
JSON floats are rejected (binary64 is not an exact rational).

JSON parsing rules (enforced by both entry points): the text is UTF-8; every
object's keys must be unique — a duplicate key is rejected and never silently
overwritten; `NaN`, `Infinity` and `-Infinity` are rejected; any floating-point
number literal anywhere in the document is rejected (even in extra fields that
are otherwise ignored); integer literals may have arbitrary length (the
CPython int-to-str digit limit is lifted). Importing either module resets that
digit limit process-wide (`sys.set_int_max_str_digits(0)`); embedders should
account for this and impose their own resource controls on untrusted input.
Other resource limits are those of the host (memory), not a fixed bound.

## Feasible segment

For `i < j < n` the chord through `(x_i, y_i)` and `(x_j, y_j)` is the line

    f_{i,j}(x) = y_i + (y_j − y_i) · (x − x_i) / (x_j − x_i).

The segment `i → j` is **feasible** iff `|f_{i,j}(x_k) − y_k| ≤ ε` for every
`k` with `i ≤ k ≤ j`. Endpoints always have error `0`. (`PlaCert.Feas` in
`lean/PlaCert/Basic.lean` is this definition with `x, y : ℕ → ℚ` and `ε : ℚ`.)

## Feasible approximation

A **feasible approximation with `m` segments** is a sequence of sample indices

    0 = v_0 < v_1 < ⋯ < v_m = n − 1

such that every segment `v_{t} → v_{t+1}` is feasible. Every vertex lies on an
input sample: the only permitted abscissae are `x_i` and the ordinate at a
vertex is forced to be `y_i`. (`PlaCert.Approx` in `lean/PlaCert/Basic.lean`.)

The objective is the minimum `k` for which a feasible approximation with `k`
segments exists. A feasible approximation always exists: the adjacent pairs
`i → i+1` are feasible (`PlaCert.FeasChain.exists_chain`).

## Certificate format `pla-cert-v1`

```json
{
  "format": "pla-cert-v1",
  "n": n,
  "objective": k,
  "vertices": [0, v_1, …, v_{k-1}, n-1],
  "labels": [d_0, …, d_{n-1}]
}
```

with integer `k ≥ 0`, strictly increasing integer `vertices` of length `k+1`
starting at `0` and ending at `n-1`, integer labels `d_i`, and

1. `vertices` is a feasible approximation with `k` segments (upper bound),
2. `d_0 = 0`, `d_{n-1} = k`, and `d_j ≤ d_i + 1` for every feasible segment
   `i → j` (lower bound).

## Soundness theorem (Lean)

`PlaCert.certificate_sound` (`lean/PlaCert/Cert.lean`):

    d 0 = 0 → (∀ i j, Feas x y ε n i j → d j ≤ d i + 1) → d (n-1) = k →
    ∀ m, Approx x y ε n m → k ≤ m

so no feasible approximation has fewer than `k` segments. With the upper-bound
witness, `PlaCert.isOpt_of_isCertificate` gives exact optimality `IsOpt`.

## Completeness theorem (Lean)

For strictly increasing `x`, `ε ≥ 0`, `n ≥ 1`:
`PlaCert.certificate_exists` builds a certificate from the shortest-path
distance potential whenever `IsOpt x y ε n k`, and
`PlaCert.isOpt_iff_cert_and_approx` states

    IsOpt x y ε n k ↔ (∃ d, IsCertificate … d ∧ d (n−1) = k) ∧ Nonempty (Approx … k).

`PlaCert.approxEquivDagPath` is the bijection

    Approx x y ε n m ≃ DagPath (Feas x y ε n) n m

preserving `m` (the number of segments equals the number of DAG edges).

## Executable checker (`scripts/check_certificate.py`)

Pure Python 3, no third-party dependencies; a separate implementation with no
import from and no runtime dependency on the solver. All rational comparisons
are exact. The report's `checks` object records: `instance` (well-formed input:
n >= 1, lists of length n, strictly increasing rational x, rational y,
rational eps >= 0); `format` (`pla-cert-v1`); `n_match` (certificate `n` equals
the instance `n`); `objective` (non-negative integer); `labels` (n integers,
d_0 = 0, d_{n-1} = objective); `path_shape` (vertices strictly increasing
integers in [0, n-1], first 0, last n-1, objective+1 entries); `path_feasible`
(every witness segment feasible by the literal definition); `potential` (every
feasible segment satisfies d_j <= d_i + 1). Exit status is `0` iff all checks
are true and no error was recorded. Every run prints a JSON report on stdout
(including the `checks` object and error strings); a one-line verdict goes to
stderr. On a read or JSON parse failure the report has `ok: false`, `stage:
"input_parse"` and exit status is 1; on a well-parsed but rejected input the
report has `stage: "validation"`. Feasible segments are enumerated either with
the O(n^2) slope-interval characterization (default) or with the literal O(n^3)
definition (`--direct`).

Worst-case arithmetic operations: O(n^2) for the interval mode (with O(n^2)
edge storage in the current implementation); arbitrary-precision integer cost
depends on input bit length and the common denominator. The guarantee that
every run prints a report assumes valid command-line arguments, a normally
running process and available output resources.

## What is NOT claimed

- No floating-point tolerance: all data is exact rational.
- Vertices restricted to input samples (other formulations allow free vertex
  ordinates and are not covered by this specification).
- The objective is the number of segments, not the number of breakpoints.
