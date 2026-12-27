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
cp "$root/newman/"*.lean "$work/"
for m in Wide Ports Propagation TopCount Switched Rational Family EndColors RealizationV3 Groups GramBound Lattice Torsion Shape Entropy Room Minima Uniform Normalize RankGap Coker RankChange RankLoss PivotMass Deletion PivotRank PivotFactors MassBounds RowBounds Seven Selection BlocksRank Sparse SparseGeneral ChainMatrix IncidenceLoss RootRank Elementary Slow MinorSum Laplacian Coordinates GramIdentity TwoRoots KalaiDet MaximalMinor MinorTree LargeTree LogDensity LargeGroups Fast NoLimit Completion Reduction SharpAverage MaximumTree Sandwich DensityLimit LogWindow Crossover Reading UniformReading Iterated SmallDimensions VertexFloor; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
# Uniform.lean in the comparison and exchange directories has different contents.
# Build the counting theorem with an isolated Lean search path.
count="$work/counting"
mkdir "$count"
export LEAN_PATH="$count"
cp "$root/supplements/"*.lean "$root/dedekind/"*.lean "$root/connection/"*.lean "$root/comparison/"*.lean "$root/singular/"*.lean "$count/"
cp "$root/newman/LogConsequence.lean" "$count/"
for m in Counting Ratio TheoremT ZLogLog TopologyBridge Chains LowDegree Families Estimate Asymptotic CountingResult Stars Nerve Carriers Transport Tuples Simplices Uniform Geometry Compare Invariance TheoremTFinal SingularFrame Integral Quotients Fill Boxes Mesh Universal Subdivision Small Polyhedron HomologyComparison Statement LogConsequence; do
  if [[ "$m" == "LogConsequence" ]]; then
    lake env lean -DwarningAsError=true -R "$count" -o "$count/$m.olean" "$count/$m.lean" | tee -a "$work/log"
  else
    lake env lean -R "$count" -o "$count/$m.olean" "$count/$m.lean" | tee -a "$work/log"
  fi
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("torsion_coker dimension_split rank_loss boundary_rank_loss mass_rec total_loss rank_pivots const_mass g_mono mass_average mass_lower row_estimate affine_estimate seven choose_rows block_rank active_card rectangular sparse_rank compare_ranks matrix_rank boundary_comparison root_rank generator_bound elementary_bound elementary_minima elementary_normalized ordered_squares large_minor simplex_laplacian gram_act gram_quad det_of_two_roots gram_det kalai_ordered present order tree_acyclic minor_tree big_tree log_density dense_trees high_order strict_gap separation no_limit completion reduction torsion_order dominates one_minor sharp_average maximum_minor maximum_tree sandwich_sq sandwich pointwise lower_density paper_via_singular base_limit proposal_iff enclose floor_bound simple_failure below fixed_failure varying_failure allowance_limit at_or_above above order_interval iterated strict_improvement target_window bracket corr_strict threshold_window threshold_iff log_consequence upperLimit_lower small_failure".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        if m[1] != "RankGap.separation":
            needed.discard(m[1].split(".")[-1])
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
