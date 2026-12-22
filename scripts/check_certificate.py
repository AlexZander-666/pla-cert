#!/usr/bin/env python3
"""Independent executable checker for minimum-segment PLA certificates.

This file is a separate implementation with no import from or runtime dependency
on pla_solver.py; its checking logic is written independently. It reads an
instance JSON file and a certificate JSON file and verifies, with exact rational
arithmetic:

1. the instance is well formed: n >= 1, x strictly increasing, eps >= 0;
2. the certificate has format "pla-cert-v1", the right n, an integer objective
   k >= 0, and n integer labels d[0..n-1] with d[0] = 0 and d[n-1] = k;
3. vertices is strictly increasing, starts at 0, ends at n-1, and has k+1
   entries, so the k consecutive pairs are exactly k segments;
4. every one of those k segments is feasible (this is the upper-bound witness:
   the alleged approximation really is feasible with k segments);
5. for every feasible segment i -> j (0 <= i < j < n), d[j] <= d[i] + 1 (this is
   the lower-bound certificate condition).

If all five checks pass, the Lean soundness theorem `PlaCert.certificate_sound`
implies that no feasible approximation has fewer than k segments; together with
(4) the minimum is exactly k.

Feasible segments are enumerated in O(n^2) exact rational operations using the
running slope-interval characterization: for fixed i the chord i -> j with
slope s is feasible iff s lies in every interval

    [(y_k - y_i - eps)/(x_k - x_i), (y_k - y_i + eps)/(x_k - x_i)]

for i < k < j.  The subcommand --direct uses the literal O(n^3) definition
(evaluate the chord at every intermediate sample) and exists for independent
cross-checking on small instances.

Input protocol: JSON text in UTF-8; object keys must be unique; NaN/Infinity
are rejected; integer literals may have arbitrary length (the CPython
int-to-str digit limit is lifted).  Any read/parse failure is reported as a
JSON report on stdout with `ok: false`, `stage: "input_parse"` and exit status 1,
so automation can distinguish an unreadable input from a mathematical rejection
(`stage: "validation"`).  Memory is bounded only by the host.

Exit status: 0 iff the certificate is accepted, 1 otherwise. The verdict is
printed to stdout as JSON; a short human-readable line goes to stderr.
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


def strict_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON object key {key!r}")
        obj[key] = value
    return obj


def reject_constant(name):
    raise ValueError(f"non-standard JSON constant {name!r}: only exact integers or rational strings are accepted")


def reject_float(text):
    raise ValueError(f"JSON floating-point number {text!r} is not an exact rational")


def parse_json_text(text: str):
    """Strict JSON: unique object keys; no NaN/Infinity; no floating-point numbers."""
    return json.loads(text, object_pairs_hook=strict_object,
                      parse_constant=reject_constant, parse_float=reject_float)


def read_rational(value, where: str) -> Fraction:
    if isinstance(value, bool):
        raise ValueError(f"{where}: boolean is not a rational")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{where}: invalid rational {value!r}") from exc
    raise ValueError(f"{where}: expected integer or rational string, got {type(value).__name__}")


def read_instance(raw):
    """Return (n, x, y, eps) or raise ValueError."""
    if not isinstance(raw, dict):
        raise ValueError("not a JSON object")
    for key in ("n", "x", "y", "eps"):
        if key not in raw:
            raise ValueError(f"missing key {key!r}")
    n = raw["n"]
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(raw["x"], list) or not isinstance(raw["y"], list):
        raise ValueError("x and y must be lists")
    if len(raw["x"]) != n:
        raise ValueError(f"len(x) = {len(raw['x'])} != n = {n}")
    if len(raw["y"]) != n:
        raise ValueError(f"len(y) = {len(raw['y'])} != n = {n}")
    x = [read_rational(v, f"x[{i}]") for i, v in enumerate(raw["x"])]
    y = [read_rational(v, f"y[{i}]") for i, v in enumerate(raw["y"])]
    eps = read_rational(raw["eps"], "eps")
    if eps < 0:
        raise ValueError("eps must be >= 0")
    for i in range(n - 1):
        if not x[i] < x[i + 1]:
            raise ValueError(f"x not strictly increasing at index {i}")
    return n, x, y, eps


def is_int(value) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def interpolate(x, y, i, j, k) -> Fraction:
    """Exact value at x[k] of the line through samples i and j."""
    if k == i:
        return y[i]
    if k == j:
        return y[j]
    # Independent algebraic arrangement from the solver's.
    lam = (x[k] - x[i]) / (x[j] - x[i])
    return (1 - lam) * y[i] + lam * y[j]


def segment_ok(x, y, eps, i, j) -> bool:
    """Literal definition: evaluate the chord at every intermediate sample."""
    if not (0 <= i < j < len(x)):
        return False
    for k in range(i + 1, j):
        if abs(interpolate(x, y, i, j, k) - y[k]) > eps:
            return False
    return True


def feasible_pairs_direct(x, y, eps):
    """O(n^3) enumeration directly from the definition; for cross-checks."""
    n = len(x)
    pairs = []
    for i in range(n):
        for j in range(i + 1, n):
            if segment_ok(x, y, eps, i, j):
                pairs.append((i, j))
    return pairs


def integer_data(x, y, eps):
    """Scale x, y, eps by a common positive denominator L to integers."""
    denominators = [v.denominator for v in x] + [v.denominator for v in y]
    denominators.append(eps.denominator)
    L = 1
    for d in denominators:
        L = L // math.gcd(L, d) * d
    X = [v.numerator * (L // v.denominator) for v in x]
    Y = [v.numerator * (L // v.denominator) for v in y]
    E = eps.numerator * (L // eps.denominator)
    return X, Y, E


def feasible_pairs_interval(x, y, eps):
    """O(n^2) enumeration via running slope intervals (mathematically equivalent).

    For fixed i keep the intersection of the slope intervals contributed by the
    samples strictly between i and the current endpoint j.  Bound endpoints are
    stored as integer pairs (num, den) with den > 0 (den == 0 means infinite),
    so every comparison is an exact cross-multiplication.
    """
    X, Y, E = integer_data(x, y, eps)
    n = len(X)
    pairs = []
    for i in range(n - 1):
        Xi, Yi = X[i], Y[i]
        # lower bound l_n / l_d and upper bound h_n / h_d; d == 0 = infinite
        l_n = l_d = 0
        h_n = h_d = 0
        for j in range(i + 1, n):
            dx = X[j] - Xi  # > 0
            dy = Y[j] - Yi
            inside = True
            if l_d != 0 and l_n * dx > dy * l_d:
                inside = False
            if inside and h_d != 0 and dy * h_d > h_n * dx:
                inside = False
            if inside:
                pairs.append((i, j))
            # add the sample j as a constraint for later endpoints
            low = (dy - E, dx)
            high = (dy + E, dx)
            if l_d == 0 or low[0] * l_d > l_n * low[1]:
                l_n, l_d = low
            if h_d == 0 or high[0] * h_d < h_n * high[1]:
                h_n, h_d = high
            if l_d != 0 and h_d != 0 and l_n * h_d > h_n * l_d:
                break
    return pairs


def validate(instance_raw, cert_raw, method: str = "interval") -> dict:
    checks = {
        "instance": False,
        "format": False,
        "n_match": False,
        "labels": False,
        "objective": False,
        "path_shape": False,
        "path_feasible": False,
        "potential": False,
    }
    errors: list[str] = []
    report = {
        "ok": False,
        "stage": "validation",
        "errors": errors,
        "checks": checks,
        "method": method,
        "n": None,
        "objective": None,
        "feasible_edges_checked": 0,
        "path_segments_checked": 0,
        "potential_violations": 0,
    }

    # 1. instance
    try:
        n, x, y, eps = read_instance(instance_raw)
    except ValueError as exc:
        errors.append(f"instance: {exc}")
        return report
    checks["instance"] = True
    report["n"] = n

    # 2. certificate structure
    if not isinstance(cert_raw, dict):
        errors.append("certificate: not a JSON object")
        return report
    if cert_raw.get("format") != FORMAT:
        errors.append(f"certificate: format must be {FORMAT!r}, got {cert_raw.get('format')!r}")
    else:
        checks["format"] = True
    if cert_raw.get("n") != n or not is_int(cert_raw.get("n")):
        errors.append(f"certificate: n must be {n}, got {cert_raw.get('n')!r}")
    else:
        checks["n_match"] = True

    objective = cert_raw.get("objective")
    objective_ok = is_int(objective) and objective >= 0
    if not objective_ok:
        errors.append(f"certificate: objective must be a non-negative integer, got {objective!r}")
    else:
        checks["objective"] = True
        report["objective"] = objective

    labels = cert_raw.get("labels")
    labels_ok = isinstance(labels, list) and len(labels) == n and all(is_int(v) for v in labels)
    if not labels_ok:
        errors.append(f"certificate: labels must be a list of {n} integers")
    else:
        if labels[0] != 0:
            errors.append(f"certificate: labels[0] = {labels[0]} must equal 0")
        else:
            checks["labels"] = True

    if labels_ok and is_int(objective):
        if labels[n - 1] != objective:
            errors.append(
                f"certificate: labels[n-1] = {labels[n - 1]} must equal objective = {objective}")
            checks["labels"] = False

    # 3. upper-bound witness: vertices
    vertices = cert_raw.get("vertices")
    vertices_ok = isinstance(vertices, list) and all(is_int(v) for v in vertices)
    if not vertices_ok:
        errors.append("certificate: vertices must be a list of integers")
        vertices = None
    if vertices_ok:
        if is_int(objective) and len(vertices) != objective + 1:
            errors.append(
                f"certificate: len(vertices) = {len(vertices)} must equal objective+1 = "
                f"{objective + 1 if is_int(objective) else '?'}")
        if not vertices:
            errors.append("certificate: vertices is empty")
        else:
            if vertices[0] != 0:
                errors.append(f"certificate: vertices[0] = {vertices[0]} must equal 0")
            if vertices[-1] != n - 1:
                errors.append(
                    f"certificate: vertices[-1] = {vertices[-1]} must equal n-1 = {n - 1}")
            if any(not 0 <= v < n for v in vertices):
                errors.append("certificate: vertices contains an index outside 0..n-1")
            if any(vertices[t] >= vertices[t + 1] for t in range(len(vertices) - 1)):
                errors.append("certificate: vertices are not strictly increasing")
        shape_ok = (
            is_int(objective)
            and len(vertices) == objective + 1
            and bool(vertices)
            and vertices[0] == 0
            and vertices[-1] == n - 1
            and all(0 <= v < n for v in vertices)
            and all(vertices[t] < vertices[t + 1] for t in range(len(vertices) - 1))
        )
        checks["path_shape"] = shape_ok
    else:
        shape_ok = False

    # 4. every segment of the witness path is feasible (direct definition)
    if shape_ok:
        bad = []
        for a, b in zip(vertices, vertices[1:]):
            if not segment_ok(x, y, eps, a, b):
                bad.append((a, b))
        report["path_segments_checked"] = len(vertices) - 1
        if bad:
            errors.append(f"path: segment(s) not feasible: {bad}")
        else:
            checks["path_feasible"] = True

    # 5. potential condition over all feasible segments
    if labels_ok:
        if method == "direct":
            pairs = feasible_pairs_direct(x, y, eps)
        elif method == "interval":
            pairs = feasible_pairs_interval(x, y, eps)
        else:
            raise ValueError(f"unknown feasibility method {method!r}")
        feasible_edges = 0
        violations = []
        for i, j in pairs:
            feasible_edges += 1
            if labels[j] > labels[i] + 1:
                violations.append((i, j, labels[i], labels[j]))
        report["feasible_edges_checked"] = feasible_edges
        report["potential_violations"] = len(violations)
        if violations:
            errors.append(
                f"potential: {len(violations)} feasible segment(s) violate d[j] <= d[i] + 1, "
                f"first: {violations[0]}")
        else:
            checks["potential"] = True

    report["ok"] = not errors and all(checks.values())
    return report


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--instance", required=True, help="instance JSON file")
    ap.add_argument("--certificate", required=True, help="certificate JSON file")
    ap.add_argument("--direct", action="store_true",
                    help="enumerate feasible segments with the literal O(n^3) definition")
    args = ap.parse_args(argv)

    try:
        instance_raw = parse_json_text(Path(args.instance).read_text(encoding="utf-8"))
        cert_raw = parse_json_text(Path(args.certificate).read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError, MemoryError) as exc:
        report = {
            "ok": False,
            "stage": "input_parse",
            "errors": [f"input: {exc}"],
            "checks": {
                "instance": False, "format": False, "n_match": False,
                "labels": False, "objective": False, "path_shape": False,
                "path_feasible": False, "potential": False,
            },
            "method": "direct" if args.direct else "interval",
            "n": None, "objective": None,
            "feasible_edges_checked": 0, "path_segments_checked": 0,
            "potential_violations": 0,
        }
        print(json.dumps(report, indent=2, sort_keys=True))
        print(f"REJECT: input parse error: {exc}", file=sys.stderr)
        return 1

    report = validate(instance_raw, cert_raw, method="direct" if args.direct else "interval")
    report["stage"] = "validation"
    print(json.dumps(report, indent=2, sort_keys=True))
    if report["ok"]:
        print(
            f"ACCEPT: k={report['objective']} (path segments checked: "
            f"{report['path_segments_checked']}, feasible edges checked: "
            f"{report['feasible_edges_checked']}, method: {report['method']})",
            file=sys.stderr,
        )
        return 0
    print(
        f"REJECT: {len(report['errors'])} error(s); first: {report['errors'][0]}",
        file=sys.stderr,
    )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
