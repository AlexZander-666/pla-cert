#!/usr/bin/env python3
"""Exact solver for minimum-segment piecewise-linear approximation (PLA).

Problem
-------
Given samples (x_i, y_i), i = 0..n-1, with x strictly increasing, and a
vertical tolerance eps >= 0, a *feasible segment* i -> j (i < j) is the chord
through (x_i, y_i) and (x_j, y_j), provided it stays within vertical distance
eps of every sample (x_k, y_k), i <= k <= j.  A feasible approximation is a
sequence 0 = v_0 < v_1 < ... < v_m = n-1 whose consecutive chords are feasible.
The objective is the minimum number m of segments.

Algorithm
---------
The feasible-segment graph is a DAG on {0, ..., n-1} (all edges go forward).
dist[0] = 0 and dist[j] = 1 + min(dist[i] : i < j and i -> j feasible) is the
shortest-path distance, i.e. the minimum number of segments reaching j.  The
distance labels are a lower-bound certificate:

    dist[0] = 0,  dist[n-1] = k,  dist[j] <= dist[i] + 1 for every feasible i -> j.

Feasible segments out of a fixed i are found in O(n) total: the chord i -> j
has slope s = (y_j - y_i) / (x_j - x_i) and is feasible iff s lies in the
interval [lo_k, hi_k] for every k with i < k < j, where

    lo_k = (y_k - y_i - eps) / (x_k - x_i),   hi_k = (y_k - y_i + eps) / (x_k - x_i).

Scanning j upward, the running intersection of these intervals is maintained
incrementally, so the whole feasible-edge set costs O(n^2) exact rational
operations instead of O(n^3).  Once the interval is empty no later endpoint
can be feasible and the scan stops.

Input parsing uses fractions.Fraction; the O(n^2) scan clears denominators once
and then compares with integer cross-multiplications.  No floating point is used
anywhere.  JSON is parsed strictly: object keys must be unique and NaN/Infinity
are rejected.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

FORMAT = "pla-cert-v1"

# Python 3.11+ limits int<->str conversion to 4300 digits by default.  Exact
# rational inputs may legitimately be larger, so lift the limit for this tool.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def _strict_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON object key {key!r}")
        obj[key] = value
    return obj


def _reject_constant(name):
    raise ValueError(f"non-standard JSON constant {name!r}: only exact integers or rational strings are accepted")


def _reject_float(text):
    raise ValueError(f"JSON floating-point number {text!r} is not an exact rational")


def parse_json_text(text: str):
    """Strict JSON: unique object keys; no NaN/Infinity; no floating-point numbers."""
    return json.loads(text, object_pairs_hook=_strict_object,
                      parse_constant=_reject_constant, parse_float=_reject_float)


def parse_rational(value, where: str) -> Fraction:
    if isinstance(value, bool):
        raise ValueError(f"{where}: boolean is not a rational")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{where}: invalid rational {value!r}") from exc
    # JSON floats (binary64) do not represent exact rationals; reject them.
    raise ValueError(f"{where}: expected integer or rational string, got {type(value).__name__}")


def parse_instance(data) -> tuple[int, list[Fraction], list[Fraction], Fraction]:
    if not isinstance(data, dict):
        raise ValueError("instance must be a JSON object")
    for key in ("n", "x", "y", "eps"):
        if key not in data:
            raise ValueError(f"instance missing key {key!r}")
    n = data["n"]
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(data["x"], list) or not isinstance(data["y"], list):
        raise ValueError("x and y must be lists")
    if len(data["x"]) != n or len(data["y"]) != n:
        raise ValueError("x and y must both have length n")
    x = [parse_rational(v, f"x[{i}]") for i, v in enumerate(data["x"])]
    y = [parse_rational(v, f"y[{i}]") for i, v in enumerate(data["y"])]
    eps = parse_rational(data["eps"], "eps")
    for i in range(n - 1):
        if not x[i] < x[i + 1]:
            raise ValueError(f"x is not strictly increasing at index {i}")
    if eps < 0:
        raise ValueError("eps must be >= 0")
    return n, x, y, eps


def chord_value(x: list[Fraction], y: list[Fraction], i: int, j: int, k: int) -> Fraction:
    """Value at x[k] of the chord through (x[i], y[i]) and (x[j], y[j])."""
    den = x[j] - x[i]
    if den == 0:
        raise ValueError("degenerate chord: x[j] == x[i]")
    assert i < j < len(x)
    if k == i:
        return y[i]
    if k == j:
        return y[j]
    slope = (y[j] - y[i]) / den
    return y[i] + slope * (x[k] - x[i])


def segment_feasible(x: list[Fraction], y: list[Fraction], eps: Fraction,
                     i: int, j: int) -> bool:
    """Direct O(j - i) feasibility test (used by tests and as a cross-check)."""
    if not (0 <= i < j < len(x)):
        return False
    for k in range(i + 1, j):
        if abs(chord_value(x, y, i, j, k) - y[k]) > eps:
            return False
    return True


def feasible_matrix(x: list[Fraction], y: list[Fraction], eps: Fraction):
    """Reference O(n^3) feasibility matrix; kept for exhaustive cross-checks."""
    n = len(x)
    return [[(i < j and segment_feasible(x, y, eps, i, j)) for j in range(n)]
            for i in range(n)]


def scale_to_integers(x: list[Fraction], y: list[Fraction], eps: Fraction):
    """Clear denominators: integer X, Y, E with x = X/L, y = Y/L, eps = E/L."""
    dens = [v.denominator for v in x] + [v.denominator for v in y] + [eps.denominator]
    scale = math.lcm(*dens)
    X = [v.numerator * (scale // v.denominator) for v in x]
    Y = [v.numerator * (scale // v.denominator) for v in y]
    E = eps.numerator * (scale // eps.denominator)
    return X, Y, E, scale


def feasible_rows_int(X: list[int], Y: list[int], E: int):
    """Feasible successors of every i using integer cross-multiplied bounds.

    The slope bounds are kept as pairs (num, den) with den > 0, so every
    comparison is an exact integer cross-multiplication.
    """
    n = len(X)
    rows: list[list[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        Xi, Yi = X[i], Y[i]
        lo_n = 0
        lo_d = 0  # lo_d = 0 encodes -infinity
        hi_n = 0
        hi_d = 0  # hi_d = 0 encodes +infinity
        for j in range(i + 1, n):
            N = Y[j] - Yi
            D = X[j] - Xi  # > 0 because X is strictly increasing
            ok = True
            if lo_d and lo_n * D > N * lo_d:
                ok = False
            if ok and hi_d and N * hi_d > hi_n * D:
                ok = False
            if ok:
                rows[i].append(j)
            low_n, high_n = N - E, N + E
            if lo_d == 0 or low_n * lo_d > lo_n * D:
                lo_n, lo_d = low_n, D
            if hi_d == 0 or high_n * hi_d < hi_n * D:
                hi_n, hi_d = high_n, D
            if lo_d and hi_d and lo_n * hi_d > hi_n * lo_d:
                # No slope satisfies the constraints gathered so far, so no
                # later endpoint j' > j can be feasible either.
                break
    return rows


def feasible_rows(x: list[Fraction], y: list[Fraction], eps: Fraction):
    """Return, for every i, the list of j > i with i -> j feasible, in O(n^2)."""
    X, Y, E, _ = scale_to_integers(x, y, eps)
    return feasible_rows_int(X, Y, E)


def solve(x: list[Fraction], y: list[Fraction], eps: Fraction) -> dict:
    n = len(x)
    X, Y, E, _ = scale_to_integers(x, y, eps)
    rows = feasible_rows_int(X, Y, E)
    unreachable = n + 1
    dist = [unreachable] * n
    pred = [-1] * n
    dist[0] = 0
    for i in range(n - 1):
        di = dist[i]
        if di == unreachable:
            continue
        for j in rows[i]:
            cand = di + 1
            if cand < dist[j]:
                dist[j] = cand
                pred[j] = i
    k = dist[n - 1]
    if k == unreachable:
        # Cannot happen for a valid instance: the adjacent predecessor n-2 -> n-1
        # is always feasible. Kept as a fail-closed guard.
        raise ValueError(f"no feasible predecessor for sample {n - 1}")

    vertices = [n - 1]
    while vertices[-1] != 0:
        vertices.append(pred[vertices[-1]])
    vertices.reverse()
    assert len(vertices) == k + 1

    # Internal witness check by direct chord evaluation (independent of the
    # interval scan that produced the edges).
    for a, b in zip(vertices, vertices[1:]):
        assert segment_feasible(x, y, eps, a, b), (a, b)

    return {
        "format": FORMAT,
        "n": n,
        "objective": k,
        "vertices": vertices,
        "labels": dist,
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--instance", required=True, help="instance JSON file")
    ap.add_argument("--out", required=True, help="output certificate JSON file")
    ap.add_argument("--stdout", action="store_true", help="also print the certificate")
    args = ap.parse_args(argv)

    try:
        raw = parse_json_text(Path(args.instance).read_text(encoding="utf-8"))
        n, x, y, eps = parse_instance(raw)
        cert = solve(x, y, eps)
    except (OSError, ValueError, RecursionError, MemoryError) as exc:
        print(f"pla_solver: input error: {exc}", file=sys.stderr)
        return 1

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.stdout:
        print(json.dumps(cert, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
