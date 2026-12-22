#!/usr/bin/env python3
"""Consistency checks between the frozen benchmark JSON, a fresh benchmark run,
and the benchmark numbers quoted in reports/SCALE.md and
reports/VERIFICATION_20261222.md.

Compared for a fresh run against the frozen runs/benchmark.json:
  * row names and their order (must be unique and identical);
  * n, objective, expected_objective, formula_ok, feasible_segments, checker_ok;
  * top-level sizes and passed.
Not compared (documented as variable): machine metadata and wall-clock timings.

The frozen SCALE table is compared with the frozen benchmark JSON to 4 decimal
places; the VERIFICATION headline is matched by its instance n and both times.

JSON is parsed strictly: duplicate object keys and NaN/Infinity are rejected
(floating-point timing values are allowed). `--selftest` injects known faults
(duplicate row names, missing fields, changed values, altered verification
summary, false top-level passed flag, empty sizes, explicit null/array/number
for --latest, duplicate JSON object keys) and requires each to be reported.

Exit status 0 iff all checks pass. Writes runs/report_consistency.json.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

REQUIRED_ROW_KEYS = (
    "name", "n", "objective", "expected_objective", "formula_ok",
    "feasible_segments", "checker_ok", "solver_seconds", "checker_seconds",
)
NON_TIMING_KEYS = (
    "n", "objective", "expected_objective", "formula_ok",
    "feasible_segments", "checker_ok",
)
VERIFICATION_RE = re.compile(
    r"^Worst-case check: n = (\d+) all-feasible: solve ([0-9.]+) s, check ([0-9.]+) s$",
    re.MULTILINE,
)


def strict_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON object key {key!r}")
        obj[key] = value
    return obj


def reject_constant(name):
    raise ValueError(f"non-standard JSON constant {name!r}")


def parse_benchmark_text(text: str, label: str, mismatches: list[str]):
    try:
        return json.loads(text, object_pairs_hook=strict_object,
                          parse_constant=reject_constant)
    except (ValueError, json.JSONDecodeError) as exc:
        mismatches.append(f"{label}: cannot parse: {exc}")
        return None


def strict_equal(a, b) -> bool:
    """Equality that also requires identical JSON types (True != 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return set(a) == set(b) and all(strict_equal(a[k], b[k]) for k in a)
    return a == b


def _is_int(value) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def validate_benchmark_doc(doc, label: str, mismatches: list[str]) -> list[dict]:
    if not isinstance(doc, dict):
        mismatches.append(f"{label}: not a JSON object")
        return []
    rows = doc.get("rows")
    if not isinstance(rows, list) or not rows:
        mismatches.append(f"{label}: rows missing or empty")
        return []
    sizes = doc.get("sizes")
    if not isinstance(sizes, list) or not sizes:
        mismatches.append(f"{label}: top-level sizes missing or empty")
        sizes = None
    elif not all(_is_int(v) and v > 0 for v in sizes):
        mismatches.append(f"{label}: sizes must be positive integers")
        sizes = None
    elif sizes != sorted(set(sizes)):
        mismatches.append(f"{label}: sizes must be sorted and unique")
        sizes = None

    names = []
    valid_rows = []
    for index, row in enumerate(rows):
        if not isinstance(row, dict):
            mismatches.append(f"{label}: row {index} is not an object")
            continue
        valid_rows.append(row)
        missing = [key for key in REQUIRED_ROW_KEYS if key not in row]
        if missing:
            mismatches.append(f"{label}: row {index} missing fields {missing}")
        name = row.get("name")
        names.append(name)
        if not isinstance(name, str):
            mismatches.append(f"{label}: row {index} name must be a string")
        else:
            match = re.match(r"^(all_feasible|sawtooth100)_n(\d+)$", name)
            if match is None:
                mismatches.append(f"{label}: row {index} has bad name {name!r}")
            elif row.get("n") != int(match.group(2)):
                mismatches.append(f"{label}: row {name!r} n={row.get('n')!r} does not match its name")
            elif name.startswith("all_feasible"):
                if row.get("expected_objective") is not None:
                    mismatches.append(f"{label}: row {name!r} expected_objective must be null")
            else:
                if not _is_int(row.get("expected_objective")):
                    mismatches.append(f"{label}: row {name!r} expected_objective must be an integer")
                elif row.get("objective") != row.get("expected_objective"):
                    mismatches.append(f"{label}: row {name!r} objective != expected_objective")
        if not _is_int(row.get("objective")):
            mismatches.append(f"{label}: row {index} objective must be an integer")
        if row.get("formula_ok") is not True:
            mismatches.append(f"{label}: row {index} formula_ok is not true")
        if row.get("checker_ok") is not True:
            mismatches.append(f"{label}: row {index} checker_ok is not true")
        if not (_is_int(row.get("feasible_segments")) and row["feasible_segments"] >= 1):
            mismatches.append(f"{label}: row {index} feasible_segments must be a positive integer")
        for key in ("solver_seconds", "checker_seconds"):
            value = row.get(key)
            if isinstance(value, bool) or not isinstance(value, (int, float)) or value < 0:
                mismatches.append(f"{label}: row {index} {key} must be a non-negative number")

    if all(isinstance(name, str) for name in names):
        if len(set(names)) != len(names):
            mismatches.append(f"{label}: duplicate row names {sorted(n for n in names if names.count(n) > 1)}")
        if sizes is not None:
            expected_names = ({f"all_feasible_n{v}" for v in sizes}
                              | {f"sawtooth100_n{v}" for v in sizes})
            if set(names) != expected_names:
                missing = sorted(expected_names - set(names))
                unexpected = sorted(set(names) - expected_names)
                mismatches.append(
                    f"{label}: row name set does not match sizes "
                    f"(missing {missing}, unexpected {unexpected})")
    if doc.get("passed") is not True:
        mismatches.append(f"{label}: top-level passed is not true")
    return valid_rows


def expected_scale_rows(frozen_rows: list[dict]) -> list[dict]:
    expected = []
    needed = ("n", "objective", "expected_objective", "feasible_segments",
              "solver_seconds", "checker_seconds")
    for row in frozen_rows:
        name = row.get("name", "")
        if name.startswith("all_feasible"):
            instance, closed = "all_feasible", "—"
        elif name.startswith("sawtooth100"):
            instance, closed = "sawtooth100", str(row.get("expected_objective"))
        else:
            expected.append({"error": f"unknown row name {name!r}"})
            continue
        missing = [key for key in needed if key not in row]
        if missing:
            expected.append({"error": f"row {name!r} missing {missing}"})
            continue
        expected.append({
            "instance": instance, "n": row["n"], "k": row["objective"],
            "k_closed": closed, "segments": f"{row['feasible_segments']:,}",
            "solve": f"{row['solver_seconds']:.4f}",
            "check": f"{row['checker_seconds']:.4f}",
        })
    return expected


def parse_scale_rows(scale_text: str) -> list[dict]:
    parsed = []
    for line in scale_text.splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 7 and cells[0] in ("all_feasible", "sawtooth100"):
            try:
                parsed.append({
                    "instance": cells[0], "n": int(cells[1]), "k": int(cells[2]),
                    "k_closed": cells[3], "segments": cells[4],
                    "solve": cells[5], "check": cells[6],
                })
            except ValueError:
                parsed.append({"error": f"unparsable table row: {line}"})
    return parsed


def run_checks(frozen, latest, scale_text: str, verification_text: str,
               latest_expected: bool = False) -> list[str]:
    mismatches: list[str] = []
    frozen_rows = validate_benchmark_doc(frozen, "frozen benchmark", mismatches)
    if latest_expected and latest is None:
        mismatches.append("latest benchmark: --latest was given but no valid JSON object was parsed")
    if latest is not None:
        latest_rows = validate_benchmark_doc(latest, "latest benchmark", mismatches)
        frozen_names = [r.get("name") for r in frozen_rows]
        latest_names = [r.get("name") for r in latest_rows]
        if frozen_names != latest_names:
            mismatches.append("latest run row names/order differ from frozen benchmark")
        frozen_by_name = {r.get("name"): r for r in frozen_rows}
        for row in latest_rows:
            name = row.get("name")
            if name not in frozen_by_name:
                continue
            for key in NON_TIMING_KEYS:
                got = row.get(key, "<missing>")
                want = frozen_by_name[name].get(key, "<missing>")
                if not strict_equal(got, want):
                    mismatches.append(
                        f"latest {name}.{key}={got!r} != frozen {want!r}")
        if isinstance(latest, dict) and not strict_equal(latest.get("sizes"), frozen.get("sizes")):
            mismatches.append("latest top-level sizes differ from frozen benchmark")

    # SCALE table vs frozen JSON
    expected_rows = expected_scale_rows(frozen_rows)
    parsed_rows = parse_scale_rows(scale_text)
    seen_pairs = [(r.get("instance"), r.get("n")) for r in parsed_rows]
    if len(set(seen_pairs)) != len(seen_pairs):
        mismatches.append("SCALE table contains duplicate (instance, n) rows")
    if len(parsed_rows) != len(expected_rows):
        mismatches.append(
            f"SCALE table has {len(parsed_rows)} rows, benchmark has {len(expected_rows)}")
    for index, (got, want) in enumerate(zip(parsed_rows, expected_rows)):
        if "error" in want or "error" in got:
            mismatches.append(f"row {index}: {got.get('error') or want.get('error')}")
        elif got != want:
            mismatches.append(f"row {index}: SCALE={got} != benchmark={want}")

    # VERIFICATION headline must be unique, bind the largest scale and both timings.
    matches = list(VERIFICATION_RE.finditer(verification_text))
    if len(matches) != 1:
        mismatches.append(
            f"VERIFICATION headline must occur exactly once (found {len(matches)})")
    else:
        match = matches[0]
        n_value, solve_s, check_s = int(match.group(1)), match.group(2), match.group(3)
        sizes = frozen.get("sizes") if isinstance(frozen, dict) else None
        max_size = max(sizes) if isinstance(sizes, list) and sizes and all(_is_int(v) for v in sizes) else None
        if max_size is None or n_value != max_size:
            mismatches.append(
                f"VERIFICATION headline n={n_value} must equal the largest frozen size {max_size}")
        candidates = [r for r in frozen_rows
                      if r.get("name") == f"all_feasible_n{n_value}"]
        if not candidates:
            mismatches.append(f"VERIFICATION headline n={n_value} has no frozen benchmark row")
        else:
            row = candidates[0]
            if (f"{row['solver_seconds']:.4f}" != solve_s
                    or f"{row['checker_seconds']:.4f}" != check_s):
                mismatches.append(
                    f"VERIFICATION headline timings {solve_s}/{check_s} do not match "
                    f"frozen {row['solver_seconds']:.4f}/{row['checker_seconds']:.4f}")
    return mismatches


def check_texts(frozen_text: str, latest_text: str | None,
                scale_text: str, verification_text: str):
    """Shared normal-entry logic: strict JSON parse, explicit null handling."""
    mismatches: list[str] = []
    frozen = parse_benchmark_text(frozen_text, "frozen benchmark", mismatches)
    latest_expected = latest_text is not None
    latest = None
    if latest_expected:
        latest = parse_benchmark_text(latest_text, "latest benchmark", mismatches)
    if frozen is None:
        mismatches.append("frozen benchmark: no JSON object parsed (null or unparseable)")
    else:
        mismatches.extend(run_checks(frozen, latest, scale_text, verification_text,
                                     latest_expected=latest_expected))
    checked = len(frozen.get("rows", [])) if isinstance(frozen, dict) else 0
    return mismatches, checked, latest_expected


def selftest(frozen, scale_text: str, verification_text: str) -> list[dict]:
    """Each mutation must be caught by run_checks; the baseline and the allowed
    machine-metadata change must pass."""
    cases: list[tuple[str, object, bool, dict, str, str]] = []
    unset = object()

    def add(name, mutate_latest, latest_expected=True, mutate_scale=None, mutate_ver=None,
            latest_override=unset):
        latest = copy.deepcopy(frozen) if latest_override is unset else latest_override
        mut_scale = scale_text
        mut_ver = verification_text
        if mutate_latest is not None and latest is not None:
            mutate_latest(latest)
        if mutate_scale is not None:
            mut_scale = mutate_scale(scale_text)
        if mutate_ver is not None:
            mut_ver = mutate_ver(verification_text)
        cases.append((name, latest, latest_expected, mut_scale, mut_ver))

    add("baseline_ok", lambda d: None)
    add("machine_metadata_change_ok",
        lambda d: d.__setitem__("machine", {"machine": "other", "logical_cpus": 3}))
    add("duplicate_row_name",
        lambda d: d["rows"].insert(0, dict(d["rows"][0], objective=777)))
    add("missing_null_field",
        lambda d: next(r for r in d["rows"] if r["name"].startswith("all_feasible"))
        .pop("expected_objective"))
    add("changed_objective",
        lambda d: d["rows"][0].__setitem__("objective", 99))
    add("top_passed_false", lambda d: d.__setitem__("passed", False))
    add("sizes_empty", lambda d: d.__setitem__("sizes", []))
    add("wrong_bool_type", lambda d: d["rows"][0].__setitem__("checker_ok", 1))
    add("latest_null", None, latest_override=None)
    add("latest_array", None, latest_override=[])
    add("latest_number", None, latest_override=5)
    add("verification_wrong_n", lambda d: None,
        mutate_ver=lambda s: s.replace("Worst-case check: n = 4000", "Worst-case check: n = 123"))
    add("scale_changed_time", lambda d: None,
        mutate_scale=lambda s: s.replace("2.5501", "9.5501"))
    add("no_latest_flag_ok", None, latest_expected=False, latest_override=None)

    results = []
    for name, latest, latest_expected, mut_scale, mut_ver in cases:
        mismatches = run_checks(frozen, latest, mut_scale, mut_ver,
                                latest_expected=latest_expected)
        expected_pass = name in ("baseline_ok", "machine_metadata_change_ok", "no_latest_flag_ok")
        passed = (not mismatches) if expected_pass else bool(mismatches)
        results.append({"name": name, "expected": "pass" if expected_pass else "mismatch",
                        "mismatches": mismatches[:5], "passed": passed})

    # Mutate the frozen document itself: structural errors must be reported, not raised.
    frozen_mutations = []
    bad = copy.deepcopy(frozen); bad["sizes"][0] = 999
    frozen_mutations.append(("frozen_sizes_changed", bad))
    bad = copy.deepcopy(frozen); bad["rows"][0]["checker_ok"] = False
    frozen_mutations.append(("frozen_checker_ok_false", bad))
    bad = copy.deepcopy(frozen); bad["rows"][0].pop("objective", None)
    frozen_mutations.append(("frozen_row_missing_objective", bad))
    for name, bad_frozen in frozen_mutations:
        try:
            mismatches = run_checks(bad_frozen, None, scale_text, verification_text)
            passed = bool(mismatches)
            detail = mismatches[:5]
        except Exception as exc:  # must not raise
            passed = False
            detail = [f"raised {type(exc).__name__}: {exc}"]
        results.append({"name": name, "expected": "mismatch", "mismatches": detail,
                        "passed": passed})

    # Verification duplicates / smaller-scale headline must fail.
    for name, mut_ver in (
        ("verification_duplicate_summary",
         lambda s: s + "\n" + s[s.index("Worst-case check:"):].splitlines()[0] + "\n"),
        ("verification_uses_nonmax_scale",
         lambda s: s.replace("Worst-case check: n = 4000", "Worst-case check: n = 250")
                    .replace("solve 2.5501 s, check 4.2841 s", "solve 0.0156 s, check 0.0226 s")),
    ):
        mismatches = run_checks(frozen, None, scale_text, mut_ver(verification_text))
        results.append({"name": name, "expected": "mismatch", "mismatches": mismatches[:5],
                        "passed": bool(mismatches)})

    # Parse-level selftest: duplicate JSON object keys must be rejected.
    good_text = json.dumps(frozen)
    bad_text = good_text.replace('"objective": 1', '"objective": 777, "objective": 1', 1)
    parse_results = []
    for name, text, expect_ok in (("parse_baseline_ok", good_text, True),
                                  ("parse_duplicate_key", bad_text, False)):
        probe: list[str] = []
        doc = parse_benchmark_text(text, "selftest", probe)
        ok = (doc is not None) == expect_ok
        parse_results.append({"name": name, "passed": ok, "mismatches": probe[:3]})
    return results + parse_results


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--benchmark", default=str(ROOT / "runs" / "benchmark.json"))
    ap.add_argument("--latest", default=None)
    ap.add_argument("--scale", default=str(ROOT / "reports" / "SCALE.md"))
    ap.add_argument("--verification", default=str(ROOT / "reports" / "VERIFICATION_20261222.md"))
    ap.add_argument("--out", default=str(ROOT / "runs" / "report_consistency.json"))
    ap.add_argument("--selftest", action="store_true",
                    help="run fault-injection self-tests instead of the repository check")
    args = ap.parse_args(argv)

    scale_text = Path(args.scale).read_text(encoding="utf-8")
    verification_text = Path(args.verification).read_text(encoding="utf-8")

    if args.selftest:
        mismatches: list[str] = []
        baseline_text = Path(args.benchmark).read_text(encoding="utf-8")
        frozen = parse_benchmark_text(baseline_text, "selftest benchmark", mismatches)
        if frozen is None:
            mismatches.append("selftest benchmark: no JSON object parsed")
        else:
            validate_benchmark_doc(frozen, "selftest benchmark", mismatches)
        if mismatches:
            result = {"selftest_passed": False, "baseline_errors": mismatches}
            print(json.dumps(result, indent=2, sort_keys=True))
            return 1
        results = selftest(frozen, scale_text, verification_text)
        # Entry-level text probes for the normal main() path.
        text_probes = [
            ("text_baseline_ok", baseline_text, None, True),
            ("text_frozen_null_no_latest", "null", None, False),
            ("text_frozen_null_valid_latest", "null", baseline_text, False),
            ("text_both_null", "null", "null", False),
            ("text_frozen_array", "[]", None, False),
            ("text_frozen_number", "5", None, False),
            ("text_frozen_string", "\"x\"", None, False),
            ("text_frozen_empty_object", "{}", None, False),
            ("text_latest_null", baseline_text, "null", False),
            ("text_latest_array", baseline_text, "[]", False),
        ]
        for name, f_text, l_text, expect_pass in text_probes:
            probe_mismatches, _, _ = check_texts(f_text, l_text, scale_text, verification_text)
            results.append({"name": name, "expected": "pass" if expect_pass else "mismatch",
                            "mismatches": probe_mismatches[:5],
                            "passed": (not probe_mismatches) if expect_pass else bool(probe_mismatches)})
        ok = all(row["passed"] for row in results)
        result = {"selftest_passed": ok, "selftest": results}
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0 if ok else 1

    frozen_text = Path(args.benchmark).read_text(encoding="utf-8")
    latest_text = (Path(args.latest).read_text(encoding="utf-8")
                   if args.latest is not None else None)
    mismatches, checked, latest_expected = check_texts(
        frozen_text, latest_text, scale_text, verification_text)

    result = {
        "passed": not mismatches,
        "frozen_rows_checked": checked,
        "latest_checked": latest_expected,
        "mismatches": mismatches,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if not mismatches else 1


if __name__ == "__main__":
    raise SystemExit(main())
