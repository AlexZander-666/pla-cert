#!/usr/bin/env python3
"""Small-instance cross-check: exhaustive enumeration versus the DP solver.

The exhaustive search and the counting DP use a division-free geometric
predicate implemented in this file (independent of pla_solver's O(n^2) interval
feasibility). On every instance the independent matrix is compared with both
the solver's direct-interpolation matrix and the solver's O(n^2) interval
matrix.

For every random small instance (n <= 8), this script computes

* the minimum number of segments by exhaustive enumeration of all vertex
  sequences 0 = v_0 < ... < v_m = n-1 with feasible consecutive segments, and
  the number of optimal vertex sequences;
* the same minimum by the dynamic program in pla_solver.py, its number of
  optimal paths, and validates the emitted certificate with the independent
  checker check_certificate.py.

All three views must agree. The random generator is seeded, so the whole
comparison is reproducible.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import pla_solver  # noqa: E402
import check_certificate  # noqa: E402


def independent_feasible(x, y, eps, i, j):
    """Division-free feasibility predicate used by this cross-check:

    |(y_k - y_i)(x_j - x_i) - (x_k - x_i)(y_j - y_i)| <= eps (x_j - x_i)
    for every i < k < j (all products exact Fractions).
    """
    if not (0 <= i < j < len(x)):
        return False
    dx = x[j] - x[i]
    for k in range(i + 1, j):
        if abs((y[k] - y[i]) * dx - (x[k] - x[i]) * (y[j] - y[i])) > eps * dx:
            return False
    return True


def independent_matrix(x, y, eps):
    n = len(x)
    return [[independent_feasible(x, y, eps, i, j) for j in range(n)]
            for i in range(n)]


def brute_force(feas, n):
    """Return (min_segments, number_of_optimal_vertex_sequences)."""
    best = None
    count = 0

    def dfs(last, segs):
        nonlocal best, count
        if last == n - 1:
            if best is None or segs < best:
                best = segs
                count = 1
            elif segs == best:
                count += 1
            return
        if best is not None and segs >= best:
            # Any continuation adds at least one segment.
            return
        for nxt in range(last + 1, n):
            if feas[last][nxt]:
                dfs(nxt, segs + 1)

    dfs(0, 0)
    return best, count


def dp_count(feas, n):
    """Minimum segments and number of optimal paths by the DP recurrence."""
    dist = [0] * n
    ways = [0] * n
    ways[0] = 1
    for j in range(1, n):
        m = min(dist[i] + 1 for i in range(j) if feas[i][j])
        dist[j] = m
        ways[j] = sum(ways[i] for i in range(j) if feas[i][j] and dist[i] + 1 == m)
    return dist[n - 1], ways[n - 1]


def make_instance(rng: random.Random) -> dict:
    n = rng.randint(2, 8)
    # Strictly increasing integer abscissae, sometimes non-uniform.
    x = []
    cur = 0
    for _ in range(n):
        x.append(cur)
        cur += rng.randint(1, 3)
    y = [rng.randint(-4, 4) for _ in range(n)]
    eps = rng.choice(["0", "1/4", "1/2", "1", "3/2", "2", "5/2"])
    return {"n": n, "x": x, "y": y, "eps": eps}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--trials", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261222)
    ap.add_argument("--out", default=str(HERE.parent / "runs" / "brute_force.json"))
    args = ap.parse_args(argv)

    rng = random.Random(args.seed)
    mismatches = []
    checked = 0
    examples = []
    for trial in range(args.trials):
        raw = make_instance(rng)
        n, x, y, eps = pla_solver.parse_instance(raw)
        # Independent geometry (division-free) is used for the exhaustive and
        # counting search; it must agree with both the solver's direct
        # interpolation matrix and the solver's O(n^2) interval matrix.
        feas = independent_matrix(x, y, eps)
        direct_feas = pla_solver.feasible_matrix(x, y, eps)
        rows = pla_solver.feasible_rows(x, y, eps)
        row_sets = [set(row) for row in rows]
        interval_feas = [[j in row_sets[i] for j in range(n)] for i in range(n)]
        b_min, b_count = brute_force(feas, n)
        d_min, d_count = dp_count(feas, n)
        cert = pla_solver.solve(x, y, eps)
        report = check_certificate.validate(raw, cert)
        ok = (feas == direct_feas == interval_feas
              and b_min == d_min == cert["objective"]
              and b_count == d_count and report["ok"])
        if not ok:
            mismatches.append({
                "trial": trial, "instance": raw, "brute_min": b_min,
                "brute_count": b_count, "dp_min": d_min, "dp_count": d_count,
                "solver_objective": cert["objective"],
                "geometry_agrees": feas == direct_feas == interval_feas,
                "checker_ok": report["ok"], "checker_errors": report["errors"],
            })
        else:
            checked += 1
        if len(examples) < 5:
            examples.append({
                "trial": trial, "instance": raw, "min_segments": b_min,
                "optimal_paths": b_count,
            })

    result = {
        "trials": args.trials,
        "seed": args.seed,
        "agreed": checked,
        "mismatches": mismatches,
        "passed": not mismatches,
        "examples": examples,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({k: result[k] for k in ("trials", "seed", "agreed", "passed")}, indent=2))
    print(f"mismatches: {len(mismatches)}; result written to {out}")
    return 0 if not mismatches else 1


if __name__ == "__main__":
    raise SystemExit(main())
