#!/usr/bin/env bash
# Build the Lean library, print the axioms of every main theorem, and reject
# forbidden constructs in the sources. Exit status 0 iff everything is clean.
set -euo pipefail
cd "$(dirname "$0")/../lean"

echo "== lake build =="
lake build

echo "== forbidden constructs =="
# grep exit 0 = match found (failure), 1 = no match (good), >1 = grep error.
set +e
grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' \
    PlaCert.lean PlaCert/*.lean
grep_rc=$?
set -e
if [ "$grep_rc" -eq 0 ]; then
  echo "FORBIDDEN CONSTRUCT FOUND" >&2
  exit 1
elif [ "$grep_rc" -ne 1 ]; then
  echo "grep failed with exit code $grep_rc" >&2
  exit 1
fi

echo "== #print axioms =="
lake env lean ../scripts/Axioms.lean | tee ../runs/axioms.txt

echo "== axiom whitelist and completeness check =="
python3 - <<'PY'
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}

# Expected declarations are exactly the #print axioms lines in Axioms.lean.
expected = []
for line in open("../scripts/Axioms.lean", encoding="utf-8"):
    m = re.match(r"\s*#print axioms\s+(\S+)\s*$", line)
    if m:
        expected.append(m.group(1))
if not expected:
    print("AXIOM CHECK FAILED: no expected declarations parsed")
    sys.exit(1)
if len(expected) != len(set(expected)):
    print("AXIOM CHECK FAILED: duplicate #print axioms lines")
    sys.exit(1)

out_lines = [l.strip() for l in open("../runs/axioms.txt", encoding="utf-8") if l.strip()]
seen = []
bad = []

for line in out_lines:
    m = re.match(r"^'(.*)' depends on axioms: \[(.*)\]$", line)
    if m:
        name = m.group(1)
        names = {x.strip() for x in m.group(2).split(",") if x.strip()}
        seen.append(name)
        extra = names - allowed
        if extra:
            bad.append(f"{name}: extra axioms {sorted(extra)}")
        continue
    m = re.match(r"^'(.*)' does not depend on any axioms$", line)
    if m:
        seen.append(m.group(1))
        continue
    bad.append("unexpected line: " + line)

if len(seen) != len(set(seen)):
    bad.append("duplicate declarations in axiom output")
missing = sorted(set(expected) - set(seen))
unexpected = sorted(set(seen) - set(expected))
if missing:
    bad.append(f"missing declarations: {missing}")
if unexpected:
    bad.append(f"unexpected declarations: {unexpected}")
if len(out_lines) != len(expected):
    bad.append(f"output line count {len(out_lines)} != expected {len(expected)}")

if bad:
    print("AXIOM CHECK FAILED:")
    for b in bad:
        print("  " + b)
    sys.exit(1)
print(f"axiom whitelist OK: {len(expected)} declarations, unique and complete; "
      "only propext / Classical.choice / Quot.sound (or none)")
PY
