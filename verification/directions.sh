#!/usr/bin/env bash
# Run from a fresh checkout with elan, Bash and Python 3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd "$root/kochen-specker-s3-6"
lean --version
lake exe cache get
lake build PHYSICS_NOGO_C01_LEAN_R2_MAIN
export LEAN_PATH="$work"
cp "$root/projections/"*.lean "$work/"
cp "$root/directions/"*.lean "$work/"
for m in Reflection Atoms Valuation MatrixColoring ProjectionKS HalfTurns PrimitiveVector SixNorm Dictionary IntegralDirections CanonicalAxis OrthogonalColor KleinAxes KleinTriples CosetDistance; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("signs three additive finite_sum of_group projection_coloring projection_explicit".split())
exact = set("KSProbe.Axes.axis_turn KSProbe.Axes.fixed KSProbe.Axes.bezout KSProbe.Axes.integral_axis KSProbe.Axes.norm_unit KSProbe.Axes.recover KSProbe.Axes.bijection KSProbe.Axes.commute KSProbe.Axes.norm_divides KSProbe.Axes.integer_directions KSProbe.Axes.exponent KSProbe.Axes.unique_axis KSProbe.Axes.characterization KSProbe.Axes.cross_closed KSProbe.Axes.pair_rule KSProbe.Axes.three_axes KSProbe.Axes.triple_injective KSProbe.Axes.triple_equiv KSProbe.Axes.triple_membership KSProbe.Axes.distance KSProbe.Axes.distance_old KSProbe.Axes.bad_midpoint".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        exact.discard(m[1])
        needed.discard(m[1].removeprefix("KSProbe.Proj."))
needed |= exact
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
