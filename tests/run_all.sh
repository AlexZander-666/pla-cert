#!/usr/bin/env bash
# End-to-end verification:
#   1. solve every test case and accept its certificate with the independent checker
#   2. cross-check the O(n^2) interval feasibility against the literal O(n^3)
#      definition and the solver/checker pipeline on random instances
#   3. cross-check 300 random small instances against exhaustive enumeration
#   4. run 21 corrupted-certificate negative tests
#   5. benchmark exact solver/checker up to n = 4000
#   5b. assert reports match the frozen benchmark JSON
#   6. rebuild the Lean library, ban forbidden constructs, whitelist axioms
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1. solve + check every test case =="
mkdir -p runs/certs
for inst in tests/cases/*.json; do
  name="$(basename "$inst" .json)"
  python3 scripts/pla_solver.py --instance "$inst" --out "runs/certs/$name.json"
  python3 scripts/check_certificate.py --instance "$inst" \
      --certificate "runs/certs/$name.json" > "runs/check_$name.json" 2> "runs/check_$name.err"
  cat "runs/check_$name.err"
done

echo "== 2. cross-check interval feasibility against direct definition =="
python3 scripts/crosscheck_methods.py --trials 2000

echo "== 3. brute force cross-check =="
python3 scripts/brute_force.py --trials 300

echo "== 4. negative tests =="
python3 scripts/negative_tests.py

echo "== 5. benchmark (fresh run, frozen benchmark.json is not overwritten) =="
python3 scripts/benchmark.py --out runs/benchmark_latest.json

echo "== 5b. report/benchmark consistency =="
python3 scripts/check_reports.py --benchmark runs/benchmark.json --latest runs/benchmark_latest.json
python3 scripts/check_reports.py --benchmark runs/benchmark.json --selftest

echo "== 6. Lean build + axiom whitelist =="
bash scripts/check_axioms.sh

echo "ALL CHECKS PASSED"
