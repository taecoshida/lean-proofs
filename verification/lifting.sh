#!/usr/bin/env bash
# Run from a fresh checkout with elan, Bash and Python 3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd "$root/pte-eleven"
lean --version
lake exe cache get
lake build Solution
export LEAN_PATH="$work"
cp "$root/local-minima/LargePrimeWitnesses.lean" "$work/"
cp "$root/obstructions/"*.lean "$work/"
cp "$root/prescribed/"*.lean "$work/"
cp "$root/lifting/"*.lean "$work/"
for m in LargePrimeWitnesses PowerTrace Residues Opposites ShortTables WeightCheck ProfileTests Center Eleven AllPrimes Distinct Scale Rescale SmallValuations LargeValuations AllPlaces RealRoots SplitReal Simultaneous LinearLift LocalBall SeparatedRoots; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("attainment prescribed moments high_degree small_weight even19 odd19 reject check19 no11 no13 no17 no19 eight_minima local_necessity full_divisor distinct_partner scale_cert of_cert scale_unit good2 good3 good5 good7 large_lift all_places locate real_places sufficiency prescribed_constant repetitions_allowed common_witness affine_lift unit_product ball disjoint_balls separated_roots eleven".split())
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
