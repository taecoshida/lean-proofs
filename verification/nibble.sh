#!/usr/bin/env bash
# Run from a fresh checkout with elan, Bash and Python 3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd "$root/homotopy-types"
lean --version
lake exe cache get
export LEAN_PATH="$work"
cp "$root/nibble/"*.lean "$work/"
for m in PoissonMarks Fractional EventMass Survival CollisionBound SecondMoment LoadError Trim TrimMean DisjointMarks OneRound RoundBounds Rounding Blocks BlockWeights Rodl; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set()
exact = set("Nibble.mean_clear Nibble.choose_mean Nibble.Packing.bounds Nibble.Packing.joint Nibble.Packing.weighted Nibble.Packing.second Nibble.Packing.variance Nibble.trim_cost Nibble.Packing.step Nibble.Packing.retained Nibble.Packing.join Nibble.Packing.gain Nibble.cutoff_pos Nibble.Packing.rounds Nibble.rounding Nibble.Blocks.degree Nibble.Blocks.codegree Nibble.Blocks.total Nibble.Blocks.packing Nibble.Blocks.rodl".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        exact.discard(m[1])
        needed.discard(m[1].split(".")[-1])
needed |= exact
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
