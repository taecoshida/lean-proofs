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
cp "$root/removal/"*.lean "$work/"
cp "$root/slots/"*.lean "$work/"
cp "$root/simultaneous/"*.lean "$work/"
cp "$root/tracks/"*.lean "$work/"
cp "$root/familycost/"*.lean "$work/"
cp "$root/program/"*.lean "$work/"
cp "$root/panel/"*.lean "$work/"
cp "$root/wire/"*.lean "$work/"
cp "$root/schedule/"*.lean "$work/"
cp "$root/kernel/"*.lean "$work/"
for m in Wide Ports Propagation TopCount Switched Rational Family EndColors RealizationV3 Groups GramBound Lattice Torsion Shape Entropy Room Minima Uniform Normalize Profiles ModExact PowerLayers WidthLoss AddedFaces Necessity FiniteSupport ProfileDistance Geodesics Cube CyclicEndpoint TreeCube OptimalRemoval PrimeSlots SlotData SlotSmith SlotGroup Permanent Transversal InvariantFactors CyclicWidths IndexedFactors FromProfile GroupFamily CommonPrime ReindexTree Endpoint DirectSummand Network Difference Synthesis Presented Embedding Orientation Decoder Elimination Cones ColumnFaces SlotColumns CommonFaces Intersection Eventual Meet OptimalFamily BooleanPaths OptimalPair FixedFamily FlexibleLines FlexibleTrack Avoidance TrackInputs SpaceEstimates UniformTrack ProgramSpace CostFloor VaryingSlots ProductFamilies Inflate TrackReduction FixedPair CostReduction BoundedStep BinaryBudget ShortFactors ShortArrays ColumnBits TotalBudget SizedFamily SizedConsequences TransposeSign Response ReverseBoard Marking Reading IntegralTest Gates Tape Handoff LocalStep Motion SourceSignal Replay WireBoard Fits Sections Primitives Multiples Sweep ArrayData ForwardProgram ReverseProgram FitMatrices FitColumns ScriptCost AllTracks CompleteFamily FaceRanks TwoDegrees ColumnKernel AllSubsets; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("common_iff interlace geodesic dimension width_equiv width_prod width_free loss necessary push_surj exact_faces necessity face_difference common_bound genuine attained lower diameter_lower walking_bound walk_faces sharp_subpaths cube_distance kill_lower tree_cube minimal optimal_removal slots combine factor smith independent coker base_independent base_coker unfilled transversal invariant_factors cyclic_width indexed compare no_slot arrays family_presentation".split())
exact = set("SingleSlot.Degrees.top_rank SingleSlot.Degrees.full_rank SingleSlot.Degrees.kernel_iso SingleSlot.Degrees.all_subsets Film.Script.history Film.Script.add Film.Script.multiply Film.Script.accumulate Film.Script.sweep Film.Script.opposite Film.Script.direct Film.Script.backward Film.Script.realize Film.Script.fit_model Film.Script.script_cost SingleSlot.Quantitative.track_entire SingleSlot.Quantitative.track_joint SingleSlot.Quantitative.tracks SingleSlot.Quantitative.fixed_entire SingleSlot.Complete.fixed_joint SingleSlot.Complete.fixed_criterion SingleSlot.Complete.fixed_deficit SingleSlot.Complete.fixed_pair SingleSlot.Complete.price_bound SingleSlot.Complete.order_bounds SingleSlot.Complete.uniform Film.Gate.distinct Film.Gate.incident Film.Tape.uniq Film.Tape.triangle Film.Tape.transport Film.Tape.save Film.Tape.board Film.Tape.first_sign Film.Tape.stream Film.Tape.realize Film.fits Film.Board.reduce Film.Plays.dual Film.Plays.lift_values Film.Plays.off Film.Plays.model Film.assemble Triangular.bounded_difference Triangular.bounded_initial Triangular.Net.binary Triangular.Net.bounded_outputs SingleSlot.Quantitative.compact_factors SingleSlot.Quantitative.card_mono SingleSlot.Quantitative.small_arrays SingleSlot.Quantitative.rack SingleSlot.Quantitative.build_vectors SingleSlot.Quantitative.estimated SingleSlot.Quantitative.outlay_le SingleSlot.Quantitative.sized_entire SingleSlot.Quantitative.sized_joint SingleSlot.Quantitative.sized_criterion SingleSlot.Quantitative.sized_deficit SingleSlot.Quantitative.sized_pair SingleSlot.Quantitative.explicit_upper SingleSlot.Quantitative.sublinear Layers.common_prime Layers.digit_budget Layers.reindex Layers.sized Layers.distance_left Layers.dist_summand Layers.shortest Layers.construct Layers.direct_summand Layers.to_trivial Triangular.difference Triangular.Net.outputs Triangular.computed Triangular.is_tree Triangular.orientation Triangular.Net.homology Triangular.Net.tree Triangular.Net.fill Triangular.columns_offset Triangular.column_faces SingleSlot.common_span SingleSlot.chosen_span SingleSlot.realization_offset SingleSlot.realization SingleSlot.FamilyFrame.intersection SingleSlot.FamilyFrame.rank SingleSlot.FamilyFrame.all_counts SingleSlot.required SingleSlot.simultaneous_offset SingleSlot.simultaneous SingleSlot.criterion SingleSlot.gap_at SingleSlot.meet_group SingleSlot.minimal_deficit SingleSlot.deficit_iff SingleSlot.optimal SingleSlot.cube SingleSlot.subpaths SingleSlot.path SingleSlot.arbitrary_pair SingleSlot.exact_distance SingleSlot.overhead SingleSlot.vertex_ratio SingleSlot.fixed_family_limit Registers.avoid_sparse Registers.avoid_dense Registers.shift_two Registers.prime Registers.sparse Registers.dense Registers.uniform Registers.capacity Registers.positive Registers.program_space SingleSlot.Quantitative.profile_size SingleSlot.Quantitative.diameter_size SingleSlot.Quantitative.lower SingleSlot.Quantitative.fixed_lower SingleSlot.Quantitative.lost SingleSlot.Quantitative.common_profile SingleSlot.Quantitative.realize_deletions SingleSlot.Quantitative.bounds SingleSlot.Quantitative.uniform_deletions SingleSlot.Quantitative.allowance_limit SingleSlot.Quantitative.fit SingleSlot.Quantitative.max_budget SingleSlot.Quantitative.from_tracks SingleSlot.Quantitative.fixed_criterion SingleSlot.Quantitative.fixed_deficit SingleSlot.Quantitative.fixed_pair SingleSlot.Quantitative.price_bound SingleSlot.Quantitative.order_bounds SingleSlot.Quantitative.uniform".split())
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
