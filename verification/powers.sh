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
cp "$root/supplements/RankGap.lean" "$work/"
cp "$root/fixed/"*.lean "$work/"
cp "$root/kalai/"*.lean "$work/"
cp "$root/extrema/"*.lean "$work/"
cp "$root/nibble/"*.lean "$work/"
cp "$root/assembly/"*.lean "$work/"
cp "$root/powers/"*.lean "$work/"
for m in Wide Ports Propagation TopCount Switched Rational Family EndColors RealizationV3 Groups GramBound Lattice Torsion Shape Entropy Room Minima Uniform Normalize RankGap Coker RankChange RankLoss PivotMass Deletion PivotRank PivotFactors MassBounds RowBounds Seven Selection BlocksRank Sparse SparseGeneral ChainMatrix IncidenceLoss RootRank Elementary Slow MinorSum Laplacian Coordinates GramIdentity TwoRoots KalaiDet MaximalMinor MinorTree LargeTree LogDensity LargeGroups Fast NoLimit Completion Reduction SharpAverage MaximumTree Sandwich DensityLimit PoissonMarks Fractional EventMass Survival CollisionBound SecondMoment LoadError Trim TrimMean DisjointMarks OneRound RoundBounds Rounding Blocks BlockWeights Rodl CopyRows CopyEntries BlockMinor PackedDensity RootCoker ShapeCoker TreeColumns CostModel MixedBlocks BlockSums ProductCoker GroupPowers Remainders PowerRates PowerLower PowerRoom PowerLimit PowerSeparation; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set()
exact = set("HomotopyTypes.rational_acyclic HomotopyTypes.Blocks.exchange_track HomotopyTypes.Blocks.realization_v3 HomotopyTypes.Blocks.blocks_v3 HomotopyTypes.Blocks.central_groups TorsionBound.index_bound TorsionBound.torsion_representatives HomotopyTypes.torsion_square HomotopyTypes.torsion_upper VertexCost.inverse VertexCost.inverse_phi VertexCost.entropy VertexCost.capacity VertexCost.minima VertexCost.vertex_lower_aux VertexCost.absolute_upper VertexCost.two_sided VertexCost.uniform_cost VertexCost.rho_formula VertexCost.relative VertexCost.sup_ratio VertexCost.large_groups RankGap.separation RankGap.pivot_values RankGap.seven_rows HomotopyTypes.torsion_coker RankChange.dimension_split RankChange.rank_loss HomotopyTypes.boundary_rank_loss Pivot.mass_rec Pivot.total_loss Pivot.rank_pivots Pivot.const_mass Pivot.g_mono Pivot.mass_average Pivot.mass_lower Pivot.row_estimate Pivot.affine_estimate Pivot.seven Pivot.choose_rows Pivot.block_rank Pivot.active_card Pivot.rectangular Pivot.sparse_rank Pivot.compare_ranks HomotopyTypes.matrix_rank HomotopyTypes.boundary_comparison HomotopyTypes.root_rank HomotopyTypes.generator_bound HomotopyTypes.elementary_bound VertexCost.elementary_minima VertexCost.elementary_normalized Kalai.ordered_squares Kalai.large_minor Kalai.simplex_laplacian Kalai.gram_act Kalai.gram_quad Kalai.det_of_two_roots Kalai.gram_det Kalai.kalai_ordered Kalai.present Kalai.order Kalai.tree_acyclic Kalai.minor_tree Kalai.big_tree Kalai.log_density Kalai.dense_trees Kalai.high_order Kalai.strict_gap Kalai.separation Kalai.no_limit Kalai.completion Kalai.reduction Kalai.torsion_order Kalai.dominates Kalai.one_minor Kalai.sharp_average Kalai.maximum_minor Kalai.maximum_tree Kalai.sandwich_sq Kalai.sandwich Kalai.pointwise Kalai.lower_density Nibble.mean_clear Nibble.choose_mean Nibble.Packing.bounds Nibble.Packing.joint Nibble.Packing.weighted Nibble.Packing.second Nibble.Packing.variance Nibble.trim_cost Nibble.Packing.step Nibble.Packing.retained Nibble.Packing.join Nibble.Packing.gain Nibble.cutoff_pos Nibble.Packing.rounds Nibble.rounding Nibble.Blocks.degree Nibble.Blocks.codegree Nibble.Blocks.total Nibble.Blocks.packing Nibble.Blocks.rodl Assembly.place_inj Assembly.diagonal Assembly.supported Assembly.layout Assembly.power_det Assembly.replicate Assembly.packing_limits_a PowerPack.full_eq PowerPack.tor_eq PowerPack.quotient_eq PowerPack.rational PowerPack.independent PowerPack.from_faces PowerPack.cost_le PowerPack.at_cost PowerPack.loc_inj PowerPack.independent_sum PowerPack.product_coker PowerPack.tors_pi PowerPack.glue PowerPack.many PowerPack.append PowerPack.power_bound PowerPack.bounds PowerPack.lower PowerPack.near PowerPack.enough PowerPack.packing_limits_b PowerPack.separated_limits".split())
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
