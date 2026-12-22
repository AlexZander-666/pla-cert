#!/usr/bin/env python3
"""Cross-check the O(n^2) slope-interval feasibility with the literal O(n^3)
definition, and the solver/checker pipeline end to end, on random instances.

Three independent views of the feasible-segment set are compared:

* `check_certificate.feasible_pairs_direct` — evaluates every chord at every
  intermediate sample (the specification, literally);
* `pla_solver.feasible_rows` — the solver's interval scan;
* `check_certificate.feasible_pairs_interval` — the checker's interval scan.

For every random instance the solver's certificate must be accepted by both
checker modes (and the direct checker mode must accept on small instances as a
further independent check of the interval enumeration).

Exit status 0 iff no mismatch occurs. Results are written to JSON.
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


def make_instance(rng: random.Random, n_min: int = 1, n_max: int = 12) -> dict:
    n = rng.randint(n_min, n_max)
    x = [0]
    for _ in range(n - 1):
        x.append(x[-1] + rng.randint(1, 3))
    y = [rng.randint(-5, 5) for _ in range(n)]
    eps = rng.choice(["0", "1/4", "1/2", "1", "3/2", "2", "5"])
    return {"n": n, "x": x, "y": y, "eps": eps}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--trials", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261222)
    ap.add_argument("--out", default=str(HERE.parent / "runs" / "crosscheck_methods.json"))
    args = ap.parse_args(argv)

    rng = random.Random(args.seed)
    mismatches = []
    checked = 0
    for trial in range(args.trials):
        raw = make_instance(rng)
        n, x, y, eps = pla_solver.parse_instance(raw)
        rows = pla_solver.feasible_rows(x, y, eps)
        via_solver = {(i, j) for i in range(n) for j in rows[i]}
        via_direct = set(check_certificate.feasible_pairs_direct(x, y, eps))
        via_checker = set(check_certificate.feasible_pairs_interval(x, y, eps))
        cert = pla_solver.solve(x, y, eps)
        report_fast = check_certificate.validate(raw, cert)
        report_direct = check_certificate.validate(raw, cert, method="direct")
        ok = (via_solver == via_direct == via_checker
              and report_fast["ok"] and report_direct["ok"]
              and cert["objective"] == cert["labels"][-1])
        if ok:
            checked += 1
        else:
            mismatches.append({
                "trial": trial, "instance": raw,
                "rows_diff": sorted(via_solver ^ via_direct)[:10],
                "checker_diff": sorted(via_checker ^ via_direct)[:10],
                "fast_ok": report_fast["ok"], "fast_errors": report_fast["errors"],
                "direct_ok": report_direct["ok"], "direct_errors": report_direct["errors"],
            })

    # Fixed edge cases: n = 1, n = 2, exact hit eps = 0, greedy counterexample,
    # and all-feasible.  Each compares the three edge-set views and the known
    # optimum as well.
    edge_cases = [
        ({"n": 1, "x": [0], "y": [7], "eps": 0}, 0),
        ({"n": 2, "x": [0, 3], "y": [1, -2], "eps": 0}, 1),
        ({"n": 5, "x": [0, 1, 2, 3, 4], "y": [0, 1, 2, 0, 1], "eps": 1}, 2),
        ({"n": 6, "x": [0, 1, 2, 3, 4, 5], "y": [0, 0, 0, 0, 0, 0], "eps": 0}, 1),
    ]
    edge_results = []
    for raw, expected_k in edge_cases:
        n, x, y, eps = pla_solver.parse_instance(raw)
        rows = pla_solver.feasible_rows(x, y, eps)
        solver_edges = {(i, j) for i in range(n) for j in rows[i]}
        direct_edges = set(check_certificate.feasible_pairs_direct(x, y, eps))
        checker_edges = set(check_certificate.feasible_pairs_interval(x, y, eps))
        cert = pla_solver.solve(x, y, eps)
        report = check_certificate.validate(raw, cert)
        report_direct = check_certificate.validate(raw, cert, method="direct")
        ok = (solver_edges == direct_edges == checker_edges
              and cert["objective"] == expected_k
              and report["ok"] and report_direct["ok"])
        edge_results.append({
            "instance": raw, "expected_objective": expected_k,
            "objective": cert["objective"], "edges_agree":
                solver_edges == direct_edges == checker_edges,
            "vertices": cert["vertices"], "labels": cert["labels"],
            "ok": ok,
        })
        if not ok:
            mismatches.append({"edge_case": raw, "expected_objective": expected_k,
                               "errors": report["errors"]})

    result = {
        "trials": args.trials,
        "seed": args.seed,
        "agreed": checked,
        "passed": not mismatches,
        "mismatches": mismatches[:20],
        "edge_cases": edge_results,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({k: result[k] for k in ("trials", "seed", "agreed", "passed")}, indent=2))
    print(f"mismatches: {len(mismatches)}; result written to {out}")
    return 0 if not mismatches else 1


if __name__ == "__main__":
    raise SystemExit(main())
