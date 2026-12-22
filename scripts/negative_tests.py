#!/usr/bin/env python3
"""Negative tests: every corrupted certificate must be rejected by the checker.

Each case starts from a valid certificate produced by pla_solver.py for a
known instance, applies one targeted corruption, and asserts that
check_certificate.validate reports ok=False together with an error message
matching the expected substring. Exit status 0 iff every corruption is caught.
"""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import pla_solver  # noqa: E402
import check_certificate  # noqa: E402


def load_instance(name: str) -> tuple[dict, dict]:
    raw = json.loads((HERE.parent / "tests" / "cases" / name).read_text(encoding="utf-8"))
    n, x, y, eps = pla_solver.parse_instance(raw)
    cert = pla_solver.solve(x, y, eps)
    return raw, cert


def cases() -> list[tuple[str, str, callable, str]]:
    """Return (name, instance file, mutate(instance, cert) -> (instance, cert),
    expected error substring). The mutator must not mutate its inputs."""
    ex = "example_4pt.json"
    zig = "zigzag_6pt.json"
    col = "collinear_5pt.json"
    large = "large_1000_sawtooth.json"

    def set_format(inst, cert):
        c = copy.deepcopy(cert)
        c["format"] = "pla-cert-v0"
        return inst, c

    def wrong_n(inst, cert):
        c = copy.deepcopy(cert)
        c["n"] = c["n"] + 1
        return inst, c

    def labels_first_nonzero(inst, cert):
        c = copy.deepcopy(cert)
        c["labels"][0] = 1
        return inst, c

    def labels_last_mismatch(inst, cert):
        c = copy.deepcopy(cert)
        c["labels"][-1] += 1
        return inst, c

    def objective_bool(inst, cert):
        c = copy.deepcopy(cert)
        c["objective"] = True
        return inst, c

    def objective_negative(inst, cert):
        c = copy.deepcopy(cert)
        c["objective"] = -1
        return inst, c

    def label_noninteger(inst, cert):
        c = copy.deepcopy(cert)
        c["labels"][1] = "1"
        return inst, c

    def label_count_wrong(inst, cert):
        c = copy.deepcopy(cert)
        c["labels"] = c["labels"][:-1]
        return inst, c

    def vertices_not_start(inst, cert):
        c = copy.deepcopy(cert)
        c["vertices"][0] = 1
        return inst, c

    def vertices_not_end(inst, cert):
        c = copy.deepcopy(cert)
        c["vertices"][-1] = c["n"] - 2
        return inst, c

    def vertices_not_strict(inst, cert):
        c = copy.deepcopy(cert)
        if len(c["vertices"]) < 3:
            c["vertices"] = c["vertices"][:1] + c["vertices"]
        else:
            c["vertices"][1] = c["vertices"][0]
        return inst, c

    def vertices_wrong_length(inst, cert):
        c = copy.deepcopy(cert)
        c["vertices"] = c["vertices"][:-1]
        return inst, c

    def vertices_out_of_range(inst, cert):
        c = copy.deepcopy(cert)
        c["vertices"][1] = c["n"] + 5
        return inst, c

    def path_infeasible(inst, cert):
        # example_4pt: vertices [0, 2, 3]. Replace 2 by 1: chord 1 -> 3 misses
        # sample 2 (chord value 2, sample 4 at eps 0).
        c = copy.deepcopy(cert)
        assert c["vertices"] == [0, 2, 3], c["vertices"]
        c["vertices"] = [0, 1, 3]
        return inst, c

    def potential_violation(inst, cert):
        # collinear_5pt: all chords are feasible, optimum 1, labels [0,1,1,1,1].
        # Raising labels[1] to 2 keeps labels[0]=0 and labels[4]=objective=1
        # but violates d(1) <= d(0)+1 along the feasible edge 0 -> 1.
        c = copy.deepcopy(cert)
        assert c["labels"] == [0, 1, 1, 1, 1], c["labels"]
        c["labels"][1] = 2
        return inst, c

    def missing_key(inst, cert):
        c = copy.deepcopy(cert)
        del c["vertices"]
        return inst, c

    def bad_instance_x_order(inst, cert):
        i = copy.deepcopy(inst)
        i["x"] = list(i["x"])
        i["x"][1] = i["x"][0]
        return i, cert

    def bad_instance_eps(inst, cert):
        i = copy.deepcopy(inst)
        i["eps"] = "-1"
        return i, cert

    def bad_instance_float(inst, cert):
        i = copy.deepcopy(inst)
        i["y"] = list(i["y"])
        i["y"][0] = 1.5
        return i, cert

    def large_potential_violation(inst, cert):
        # large_1000_sawtooth: labels[100] = 2, labels[150] = 3 and the edge
        # 100 -> 150 is feasible (the ramp is linear). Raising labels[150] to 5
        # keeps labels[0] and labels[n-1] = objective but violates the edge.
        c = copy.deepcopy(cert)
        assert c["labels"][100] == 2 and c["labels"][150] == 3, (c["labels"][100], c["labels"][150])
        c["labels"][150] = 5
        return inst, c

    def large_path_infeasible(inst, cert):
        # Replace vertex 99 by 98: the segment 98 -> 100 crosses the jump at
        # sample 99 and is infeasible.
        c = copy.deepcopy(cert)
        assert c["vertices"][1] == 99, c["vertices"][1]
        c["vertices"][1] = 98
        return inst, c

    return [
        ("bad_format", ex, set_format, "format must be"),
        ("wrong_n", ex, wrong_n, "n must be"),
        ("labels_first_nonzero", ex, labels_first_nonzero, "labels[0]"),
        ("labels_last_mismatch", ex, labels_last_mismatch, "labels[n-1]"),
        ("objective_bool", ex, objective_bool, "objective must be"),
        ("objective_negative", ex, objective_negative, "objective must be"),
        ("label_noninteger", ex, label_noninteger, "labels must be a list"),
        ("label_count_wrong", ex, label_count_wrong, "labels must be a list"),
        ("vertices_not_start", ex, vertices_not_start, "vertices[0]"),
        ("vertices_not_end", ex, vertices_not_end, "vertices[-1]"),
        ("vertices_not_strict", ex, vertices_not_strict, "strictly increasing"),
        ("vertices_wrong_length", ex, vertices_wrong_length, "len(vertices)"),
        ("vertices_out_of_range", ex, vertices_out_of_range, "outside"),
        ("path_infeasible", ex, path_infeasible, "not feasible"),
        ("potential_violation", col, potential_violation, "violate d[j] <= d[i] + 1"),
        ("missing_vertices_key", ex, missing_key, "vertices must be a list"),
        ("bad_instance_x_order", ex, bad_instance_x_order, "strictly increasing"),
        ("bad_instance_eps", ex, bad_instance_eps, "eps must be >= 0"),
        ("bad_instance_float", ex, bad_instance_float, "expected integer or rational string"),
        ("large_potential_violation", large, large_potential_violation,
         "violate d[j] <= d[i] + 1"),
        ("large_path_infeasible", large, large_path_infeasible, "not feasible"),
    ]


def cli_raw_cases() -> list[dict]:
    """Raw-bytes tests of the two CLI entry points: strict JSON and error reports."""
    cases = []
    checker = str(HERE / "check_certificate.py")
    solver = str(HERE / "pla_solver.py")
    example_inst = (HERE.parent / "tests" / "cases" / "example_4pt.json").read_bytes()
    example_cert = {
        "format": "pla-cert-v1", "n": 4, "objective": 2,
        "vertices": [0, 2, 3], "labels": [0, 1, 1, 2],
    }

    with tempfile.TemporaryDirectory() as td:
        td = Path(td)

        def write(name: str, data: bytes) -> Path:
            path = td / name
            path.write_bytes(data)
            return path

        # 1. duplicate key in the instance (eps 0 and eps 1): must be rejected.
        dup_inst = write("dup_eps.json", b'{"n":3,"x":[0,1,2],"y":[0,1,0],"eps":0,"eps":1}')
        dup_cert = write("dup_cert_ok.json", json.dumps({
            "format": "pla-cert-v1", "n": 3, "objective": 1,
            "vertices": [0, 2], "labels": [0, 1, 1]}).encode())
        cases.append({
            "name": "cli_duplicate_instance_key", "cmd": [sys.executable, checker,
                "--instance", str(dup_inst), "--certificate", str(dup_cert)],
            "expect_exit": 1, "expect_sub": "duplicate JSON object key",
            "expect_stage": "input_parse",
        })
        # 2. duplicate key in the certificate (objective twice).
        cert_txt = ('{"format": "pla-cert-v1", "n": 4, "objective": 2, '
                    '"objective": 2, "vertices": [0, 2, 3], "labels": [0, 1, 1, 2]}')
        dup_cert2 = write("dup_objective.json", cert_txt.encode())
        ex_inst = write("example_4pt.json", example_inst)
        cases.append({
            "name": "cli_duplicate_certificate_key", "cmd": [sys.executable, checker,
                "--instance", str(ex_inst), "--certificate", str(dup_cert2)],
            "expect_exit": 1, "expect_sub": "duplicate JSON object key",
            "expect_stage": "input_parse",
        })
        # 3. malformed JSON.
        bad_json = write("bad.json", b"{")
        cases.append({
            "name": "cli_malformed_json", "cmd": [sys.executable, checker,
                "--instance", str(bad_json), "--certificate", str(dup_cert)],
            "expect_exit": 1, "expect_sub": "input parse error",
            "expect_stage": "input_parse",
        })
        # 4. non-standard NaN constant.
        nan_inst = write("nan.json", b'{"n":1,"x":[0],"y":[0],"eps":NaN}')
        n1_cert = write("n1_cert.json", json.dumps({
            "format": "pla-cert-v1", "n": 1, "objective": 0,
            "vertices": [0], "labels": [0]}).encode())
        cases.append({
            "name": "cli_nan_constant", "cmd": [sys.executable, checker,
                "--instance", str(nan_inst), "--certificate", str(n1_cert)],
            "expect_exit": 1, "expect_sub": "non-standard JSON constant",
            "expect_stage": "input_parse",
        })
        # 5. invalid UTF-8 bytes.
        bad_utf8 = write("bad_utf8.json", b"\xff\xfe")
        cases.append({
            "name": "cli_invalid_utf8", "cmd": [sys.executable, checker,
                "--instance", str(bad_utf8), "--certificate", str(n1_cert)],
            "expect_exit": 1, "expect_sub": "input parse error",
            "expect_stage": "input_parse",
        })
        # 6. 4301-digit integer must parse (digit limit lifted) and be accepted.
        big = int("9" * 4301)
        big_inst = write("big_int.json",
                         json.dumps({"n": 1, "x": [big], "y": [0], "eps": 0}).encode())
        cases.append({
            "name": "cli_long_integer_accepted", "cmd": [sys.executable, checker,
                "--instance", str(big_inst), "--certificate", str(n1_cert)],
            "expect_exit": 0, "expect_sub": "ACCEPT", "expect_stage": "validation",
        })
        # 7. solver also rejects duplicate instance keys.
        cases.append({
            "name": "cli_solver_duplicate_key", "cmd": [sys.executable, solver,
                "--instance", str(dup_inst), "--out", str(td / "out.json")],
            "expect_exit": 1, "expect_sub": "duplicate JSON object key",
            "expect_stage": None,
        })

        # 8. a floating-point number in an extra (ignored) field is still
        # rejected by the strict parser.
        float_inst = write("float_extra.json",
                           b'{"n":1,"x":[0],"y":[0],"eps":0,"meta":1.4}')
        cases.append({
            "name": "cli_float_extra_field", "cmd": [sys.executable, checker,
                "--instance", str(float_inst), "--certificate", str(n1_cert)],
            "expect_exit": 1, "expect_sub": "floating-point number",
            "expect_stage": "input_parse",
        })

        results = []
        failures = []
        for case in cases:
            proc = subprocess.run(case["cmd"], capture_output=True, text=True, timeout=60)
            ok, stage, report_ok = evaluate_cli_case(
                case, proc.returncode, proc.stdout, proc.stderr)
            results.append({
                "name": case["name"], "exit": proc.returncode,
                "expected_exit": case["expect_exit"], "stage": stage,
                "report_ok": report_ok,
                "expected_stage": case["expect_stage"],
                "ok": ok,
                "stdout": proc.stdout[-500:], "stderr": proc.stderr[-500:],
            })
            if not ok:
                failures.append(case["name"])
    return results, failures


def strict_report_json(text: str):
    """Strict JSON for checker reports: unique keys, no NaN/Infinity."""
    def hook(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ValueError(f"duplicate JSON object key {key!r}")
            obj[key] = value
        return obj

    def reject(name):
        raise ValueError(f"non-standard JSON constant {name!r}")

    return json.loads(text, object_pairs_hook=hook, parse_constant=reject)


def evaluate_cli_case(case: dict, returncode: int, stdout: str, stderr: str):
    """Evaluate one CLI result against its case.

    The expected message must appear on stderr; a missing/invalid JSON report
    is a failure whenever a structured report is expected.
    """
    ok = returncode == case["expect_exit"] and case["expect_sub"] in stderr
    stage = None
    report_ok = None
    if case["expect_stage"] is not None:
        report = None
        try:
            report = strict_report_json(stdout)
        except (ValueError, json.JSONDecodeError):
            ok = False
        if not isinstance(report, dict):
            ok = False
        else:
            stage = report.get("stage")
            report_ok = report.get("ok")
            ok = ok and (stage == case["expect_stage"])
            ok = ok and (report_ok is (case["expect_exit"] == 0))
    return ok, stage, report_ok


def cli_harness_selftest() -> list[dict]:
    """Fault injection for evaluate_cli_case: bad reports must be failures."""
    case = {"expect_exit": 1, "expect_sub": "REJECT", "expect_stage": "input_parse"}
    good_report = json.dumps({"ok": False, "stage": "input_parse"})
    probes = [
        ("good", 1, good_report, "REJECT: input parse error: x", True),
        ("empty_stdout", 1, "", "REJECT: input parse error: x", False),
        ("invalid_json", 1, "{not json", "REJECT: input parse error: x", False),
        ("json_array", 1, "[]", "REJECT: input parse error: x", False),
        ("missing_stage", 1, json.dumps({"ok": False}), "REJECT: x", False),
        ("wrong_stage", 1, json.dumps({"ok": False, "stage": "validation"}), "REJECT: x", False),
        ("ok_mismatch", 1, json.dumps({"ok": True, "stage": "input_parse"}), "REJECT: x", False),
        ("duplicate_key", 1,
         '{"ok": false, "ok": false, "stage": "input_parse"}', "REJECT: x", False),
        ("nan_constant", 1,
         '{"ok": false, "stage": "input_parse", "extra": NaN}', "REJECT: x", False),
        ("message_only_in_stdout", 1, good_report, "", False),
    ]
    rows = []
    for name, code, out, err, expected_ok in probes:
        ok, _, _ = evaluate_cli_case(case, code, out, err)
        rows.append({"name": name, "expected": expected_ok, "actual": ok,
                     "passed": ok is expected_ok})
    return rows


def main() -> int:
    failures = []
    results = []
    for name, inst_file, mutate, expected in cases():
        inst, cert = load_instance(inst_file)
        bad_inst, bad_cert = mutate(inst, cert)
        report = check_certificate.validate(bad_inst, bad_cert)
        joined = " | ".join(report["errors"])
        caught = (not report["ok"]) and (expected in joined)
        results.append({
            "name": name, "instance": inst_file, "expected": expected,
            "ok": report["ok"], "errors": report["errors"], "caught": caught,
        })
        if not caught:
            failures.append((name, expected, report["errors"]))

    cli_results, cli_failures = cli_raw_cases()
    failures.extend(cli_failures)
    selftest = cli_harness_selftest()
    selftest_failures = [row["name"] for row in selftest if not row["passed"]]
    failures.extend(selftest_failures)

    out = HERE.parent / "runs" / "negative_tests.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"results": results, "cli_results": cli_results,
                               "harness_selftest": selftest,
                               "passed": not failures},
                              indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for row in results:
        print(f"{'PASS' if row['caught'] else 'FAIL'}  {row['name']}")
    for row in cli_results:
        print(f"{'PASS' if row['ok'] else 'FAIL'}  {row['name']}")
    for row in selftest:
        print(f"{'PASS' if row['passed'] else 'FAIL'}  selftest_{row['name']}")
    print(f"{len(results)} negative cases; {len(cli_results)} raw CLI cases; "
          f"{len(selftest)} harness self-tests; {len(failures)} failure(s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
