#!/usr/bin/env bash
# Compile the sources with warnings as errors, audit the axioms and replay the
# proofs in the kernel. The Mathlib files must be in .lake/packages.
set -euo pipefail
cd "$(dirname "$0")"
packages=${1:-"$PWD/.lake/packages"}
if [[ ! -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.olean" ]]; then
    echo "Fetch the pinned dependencies with lake exe cache get." >&2
    exit 1
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/Frequency344"
paths=("$build" "$packages"/*/.lake/build/lib/lean)
export LEAN_PATH
LEAN_PATH=$(IFS=:; printf '%s' "${paths[*]}")
export LEAN_NUM_THREADS=4
lean --version
compile() {
    echo "Checking $1.lean"
    lean -DwarningAsError=true "$1.lean" -o "$build/$1.olean"
}
# Independent files are compiled at the same time.
all() { for module in "$@"; do compile "$module"; done; }
all Frequency344/{Interpolation,Price,Corner,Plane,Pairing} & first=$!
all Frequency344/{StripData,Bounds,Mixing,Clock} & second=$!
compile Frequency344/Finite
wait "$first"
wait "$second"
all Frequency344/{Order,Balance} & first=$!
compile Frequency344/Rows
wait "$first"
compile Frequency344/Suffix & first=$!
compile Frequency344/Masks
wait "$first"
compile Frequency344/Cost
compile Frequency344/Core & first=$!
compile Frequency344/Signal
wait "$first"
compile Frequency344
lean -DwarningAsError=true Audit.lean | tee "$build/audit.txt"
python3 -B -S - "$build/audit.txt" <<'PY'
from pathlib import Path
import re
import sys
requested = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
audit = Path(sys.argv[1]).read_text().splitlines()
for name in ("frequency_bound_of_entropy", "frequency_gt_of_entropy", "Rows.cost"):
    if "Frequency344." + name not in requested:
        raise SystemExit("missing final audit")
for name in requested:
    entries = [s for s in audit if s.startswith("'" + name + "' ")]
    if len(entries) != 1:
        raise SystemExit("missing or duplicate declaration " + name)
    if entries[0] == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]", entries[0])
    if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("unexpected axioms in " + name)
print("PASS  axiom audit for", len(requested), "declarations")
PY
leanchecker --verbose Frequency344
echo "PASS  conditional frequency theorem and kernel replay"
