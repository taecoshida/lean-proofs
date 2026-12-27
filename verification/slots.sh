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
lake build Solution
export LEAN_PATH="$work"
cp "$root/exchange/"*.lean "$work/"
cp "$root/supplements/Profiles.lean" "$work/"
cp "$root/layers/"*.lean "$work/"
cp "$root/removal/PrimeSlots.lean" "$work/"
cp "$root/slots/"*.lean "$work/"
for m in Wide Ports Propagation TopCount Switched Rational Family EndColors RealizationV3 Groups GramBound Lattice Torsion Shape Entropy Room Minima Uniform Normalize Profiles ModExact PowerLayers WidthLoss AddedFaces Necessity FiniteSupport ProfileDistance Geodesics Cube CyclicEndpoint TreeCube OptimalRemoval PrimeSlots SlotData SlotSmith SlotGroup Permanent Transversal InvariantFactors CyclicWidths IndexedFactors FromProfile GroupFamily; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("common_iff interlace geodesic dimension width_equiv width_prod width_free loss necessary push_surj exact_faces necessity face_difference common_bound genuine attained lower diameter_lower walking_bound walk_faces sharp_subpaths cube_distance kill_lower tree_cube minimal optimal_removal slots combine factor smith independent coker base_independent base_coker unfilled transversal invariant_factors cyclic_width indexed compare no_slot arrays family_presentation".split())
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
