#!/usr/bin/env python3
"""Benchmark the exact O(n^2) solver and independent checker on deterministic
instances, including worst-case all-feasible inputs and larger sawtooth inputs.

Each row records n, the optimum k, the number of feasible segments, and wall
times for `pla_solver.solve` and `check_certificate.validate` (interval mode).
Times are machine- and load-dependent; they are evidence of scaling, not a
portable performance claim.

Result JSON: runs/benchmark.json. Exit status 0 iff every run passes the
checker, the certificate self-consistency check, and (for the sawtooth family)
the closed-form optimum.

Sawtooth optimum for n = period*q + r (0 <= r < period):
    k = q + [r >= 2] + floor((n - 1) / period).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import pla_solver  # noqa: E402
import check_certificate  # noqa: E402


def all_feasible(n: int) -> dict:
    return {"n": n, "x": list(range(n)), "y": [0] * n, "eps": 10**9}


def sawtooth(n: int, period: int = 100) -> dict:
    return {"n": n, "x": list(range(n)), "y": [i % period for i in range(n)], "eps": 0}


def sawtooth_optimum(n: int, period: int = 100) -> int:
    """Closed form for x_i = i, y_i = i mod period, eps = 0, n >= 1, period >= 2.

    With n = period*q + r (0 <= r < period) the minimum number of segments is
    q + [r >= 2] + floor((n - 1) / period).  Each full ramp contributes one
    segment, the jump between ramps contributes one, and the trailing partial
    ramp contributes one segment only when it has at least two samples.
    period == 1 degenerates to all-zero ordinates and is rejected here.
    """
    if n < 1 or period < 2:
        raise ValueError("sawtooth_optimum requires n >= 1 and period >= 2")
    q, r = divmod(n, period)
    return q + (1 if r >= 2 else 0) + (n - 1) // period


def run_case(name: str, raw: dict, expected_objective: int | None = None) -> dict:
    n, x, y, eps = pla_solver.parse_instance(raw)
    t0 = time.perf_counter()
    cert = pla_solver.solve(x, y, eps)
    t_solve = time.perf_counter() - t0
    t0 = time.perf_counter()
    report = check_certificate.validate(raw, cert)
    t_check = time.perf_counter() - t0
    formula_ok = expected_objective is None or cert["objective"] == expected_objective
    return {
        "name": name,
        "n": n,
        "objective": cert["objective"],
        "expected_objective": expected_objective,
        "formula_ok": formula_ok,
        "feasible_segments": report["feasible_edges_checked"],
        "solver_seconds": round(t_solve, 4),
        "checker_seconds": round(t_check, 4),
        "checker_ok": report["ok"] and formula_ok,
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sizes", type=int, nargs="+", default=[250, 500, 1000, 2000, 4000])
    ap.add_argument("--out", default=str(HERE.parent / "runs" / "benchmark.json"))
    args = ap.parse_args(argv)

    rows = []
    for n in args.sizes:
        rows.append(run_case(f"all_feasible_n{n}", all_feasible(n)))
        rows.append(run_case(f"sawtooth100_n{n}", sawtooth(n),
                             expected_objective=sawtooth_optimum(n)))
    ok = all(r["checker_ok"] for r in rows)
    result = {
        "machine": {
            "machine": platform.machine(),
            "logical_cpus": os.cpu_count(),
            "python": sys.version.split()[0],
            "platform": platform.platform(),
        },
        "sizes": args.sizes,
        "passed": ok,
        "rows": rows,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for r in rows:
        print(f"{r['name']:<24} n={r['n']:<5} k={r['objective']:<4} "
              f"edges={r['feasible_segments']:<8} solve={r['solver_seconds']:.3f}s "
              f"check={r['checker_seconds']:.3f}s ok={r['checker_ok']}")
    print(f"passed={ok}; result written to {out}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
