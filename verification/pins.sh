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
cp "$root/supplements/PinnedSource.lean" "$work/"
cp "$root/pins/"*.lean "$work/"
for m in PinnedSource Percolation Permission Vanishing Variational ZeroGap; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("palette_size separate error_bound comparison finite_clusters finite_permissions permissions_ae measurable_finite measurable_allowed mean_tends_zero finite_energy energy_nonneg test_var test_energy trial zero_gap".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        needed.discard(m[1].split(".")[-1])
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
