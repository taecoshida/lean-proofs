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
cp "$root/bruhat/"*.lean "$work/"
cp "$root/hamilton/"*.lean "$work/"
cp "$root/descent/"*.lean "$work/"
for m in Reflection Atoms Valuation MatrixColoring ProjectionKS HalfTurns PrimitiveVector SixNorm Dictionary IntegralDirections CanonicalAxis OrthogonalColor KleinAxes KleinTriples CosetDistance ThreeAdic Intertwine Rotor ModThree IntegralLifts IntegralTest Centralizer Frames Neighbors LatticeClass OldVertices Intermediate LatticeGraph Midpoints BruhatTree TreeComparison ThreeCosets IndexFormula FieldLattices Homothetic FieldClasses LatticeBridge TwoTurns QuaternionLift QuaternionMatrix QuaternionBasis RationalAction IntegralRepresentative ProjectiveComparison DeterminantDepth LocalPredecessor LatticeDescent FreshCosets FreshVertices FlagUniqueness CosetDescent AnotherColoring CheckRoute; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("signs three additive finite_sum of_group projection_coloring projection_explicit".split())
exact = set("KSProbe.Axes.axis_turn KSProbe.Axes.fixed KSProbe.Axes.bezout KSProbe.Axes.integral_axis KSProbe.Axes.norm_unit KSProbe.Axes.recover KSProbe.Axes.bijection KSProbe.Axes.commute KSProbe.Axes.norm_divides KSProbe.Axes.integer_directions KSProbe.Axes.exponent KSProbe.Axes.unique_axis KSProbe.Axes.characterization KSProbe.Axes.cross_closed KSProbe.Axes.pair_rule KSProbe.Axes.three_axes KSProbe.Axes.triple_injective KSProbe.Axes.triple_equiv KSProbe.Axes.triple_membership KSProbe.Axes.distance KSProbe.Axes.distance_old KSProbe.Axes.bad_midpoint KSProbe.BT.root KSProbe.BT.pure_det KSProbe.BT.compose KSProbe.BT.rotation KSProbe.BT.rank_one KSProbe.BT.divisible KSProbe.BT.D_lift KSProbe.BT.octa_lift KSProbe.BT.all_lift KSProbe.BT.unit_integral KSProbe.BT.central KSProbe.BT.proportional KSProbe.BT.stabilizer KSProbe.BT.coset KSProbe.BT.first_factor KSProbe.BT.generate KSProbe.BT.homothety KSProbe.BT.vertex_eq KSProbe.BT.injective KSProbe.BT.onto KSProbe.BT.act_mk KSProbe.BT.adjacent_factor KSProbe.BT.neighbor_iff KSProbe.BT.four KSProbe.BT.midpoint_inj KSProbe.BT.midpoint_surj KSProbe.BT.lattice_tree KSProbe.BT.sphere_distance KSProbe.BT.subdivision_tree KSProbe.BT.subdivisionAction KSProbe.BT.bruhat_tits KSProbe.BT.step_index KSProbe.BT.index_formula KSProbe.BT.frame_of_full KSProbe.BT.full_frame KSProbe.BT.integral_rep KSProbe.BT.full_model KSProbe.BT.model_lattice KSProbe.BT.field_class KSProbe.BT.index_transfer KSProbe.BT.field_action KSProbe.BT.all_classes KSProbe.BT.same_class KSProbe.BT.edges KSProbe.BT.two_turns KSProbe.BT.half_turn KSProbe.BT.lift_exists KSProbe.BT.lift_unique KSProbe.BT.formula KSProbe.BT.norm_det KSProbe.BT.adjoint KSProbe.BT.integer_vec KSProbe.BT.quaternion_basis KSProbe.BT.pure_basis KSProbe.BT.isotropic KSProbe.BT.pg_equal KSProbe.BT.pg_lift KSProbe.BT.rho KSProbe.BT.integral_lift KSProbe.BT.pgl_clear KSProbe.BT.acts_on_lattices KSProbe.BT.quaternion_comparison KSProbe.BT.Independent.normalized KSProbe.BT.Independent.depth_primitive KSProbe.BT.Independent.prev KSProbe.BT.Independent.next_iff KSProbe.BT.Independent.by_lattices KSProbe.BT.Independent.unit_integral KSProbe.BT.Independent.coset KSProbe.BT.Independent.phi KSProbe.BT.Independent.neighbor_iff KSProbe.BT.Independent.lattice_is_tree KSProbe.BT.Independent.one_mid KSProbe.BT.Independent.mid_sum KSProbe.BT.Independent.coset_is_tree KSProbe.BT.Independent.via_lattices KSProbe.BT.Independent.coloring_by_lattices".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        exact.discard(m[1])
        needed.discard(m[1].removeprefix("KSProbe.Proj."))
assert "Lattice proof dependency check passed." in Path(sys.argv[1]).read_text()
needed |= exact
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
