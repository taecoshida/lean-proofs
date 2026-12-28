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
cp "$root/ordered/"*.lean "$work/"
cp "$root/transfer/"*.lean "$work/"
cp "$root/unpin/"*.lean "$work/"
cp "$root/links/"*.lean "$work/"
cp "$root/bernoulli/"*.lean "$work/"
cp "$root/merger/"*.lean "$work/"
cp "$root/density/"*.lean "$work/"
cp "$root/seeds/"*.lean "$work/"
cp "$root/shore/"*.lean "$work/"
for m in PinnedSource Percolation Permission Vanishing Variational ZeroGap Resampling ProductLaw Averaging Orthogonality Colors Pairing OrderedBound BinaryLaw Forcing Radial BoxMoves FiniteBox BoxLaw ShiftPaths Restriction EnergyBound InfiniteTransfer Prefix PrefixCost OpenSet WalkCost BillBound CompareRules Entrance ConnectedMoves LocalTests ProjectionLaw GapTests CubeIndex RadialIndex Clipped Clamp OrdinaryLink ShellRead FirstFailure TwoEvents SourceReach RadialChain OrdinaryGap LargeComponent Selection LinkProbability PolynomialTail LocalUniqueness BlockStep BlockBypass BlockTower BlockProbability BlockDecay BlockGap OriginTest SingleBox CoarseGrid MassStep ScaleFree InfiniteArms Abundance SiteCoupling Supercritical Merger FiniteMean Overlay VarianceLift LegalSite EnergyLift UniformLift IntervalEstimate OrdinaryEstimate DensityConclusion Derivative Bulk BoundaryLabels SeedArms SeedDrop SeedLaw Surface IntervalArms SeedSpan SeedMesh SeedCriterion FiniteCrossing Trials SplitTrial ReachSites Reseed Window Escape Island TwoSides Midpoint Senders Advance Repeat Amplify Contact Layers Ocean Moment Trapped SurfaceTail Rim Growth Many Wide OpenMass Array Corridor ConnectionScale PinnedGap; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set()
exact = set("Shore.step Shore.harris Shore.merged Shore.across Shore.freeze_reach Shore.resample Shore.window Shore.plenty Shore.escape Shore.island_edge Shore.dichotomy Shore.midpoint Shore.enough Shore.progress Shore.wager Shore.on_win Shore.amplify Shore.many_contacts Shore.dominate Shore.access Shore.at_sea Shore.low_price Shore.high_price Shore.tail Shore.rim_tail Shore.grow_step Shore.many Shore.wide_gap_of_corridors Shore.pigeon Shore.abundant_paths Shore.good_pair Shore.likely Shore.regular Shore.supercritical_gap Shore.pinned_gap Shore.uniform_bound Seeds.russo Seeds.small_total Seeds.block_derivative Seeds.loses_label Seeds.exit_at Seeds.reaches_edge Seeds.drop_if_fork Seeds.score_fall Seeds.risk_bound Seeds.bulk_cost Seeds.two_arms Seeds.small_fork Seeds.missing_le Seeds.chosen_long Seeds.adjacent Seeds.mesh Seeds.mesh_mass Seeds.finite_span Seeds.gap_of_corridors Seeds.finite_law Seeds.certified Seeds.sufficient Seeds.paper_from_crossings Seeds.crossing_obstruction Density.sum_step Density.total_mean Density.step_var Density.spread_le Density.action_le Density.energy_lift Density.box_lift Density.lift_uniform Density.positive_lift Density.zero_subcritical Density.interval_obstruction Density.gap_interval Density.gap_one_lower Density.estimate_merges Density.paper_from_estimate Density.paper_from_rational Density.uniform_above Density.from_sequence Renormalization.meshBlock Renormalization.mass_square Renormalization.scale_free Renormalization.dry_outside Renormalization.extinction_zero Renormalization.theta_mono Renormalization.crit_bounds Renormalization.supercritical Renormalization.abundance Renormalization.S1_merges Renormalization.gap_of_merge Renormalization.pinned_merger Renormalization.persistent_separation Renormalization.initial Renormalization.interpolate Renormalization.connect Renormalization.joint_tower Renormalization.disjoint_failure Renormalization.initial_failure Renormalization.tower_trigger Renormalization.finite_scale_gap Renormalization.dense_gap Renormalization.percolates Renormalization.stationary Renormalization.ordinaryBlock Renormalization.test_law Renormalization.single_box Renormalization.S1_passes Renormalization.pinned_single_box PinnedSource.palette_size PinnedSource.separate PinnedSource.error_bound PinnedSource.comparison PinnedSource.finite_clusters PinnedSource.finite_permissions PinnedSource.permissions_ae PinnedSource.measurable_finite PinnedSource.measurable_allowed PinnedSource.mean_tends_zero PinnedSource.finite_energy PinnedSource.energy_nonneg PinnedSource.test_var PinnedSource.test_energy PinnedSource.trial PinnedSource.zero_gap Ordered.mass_sum Ordered.station Ordered.telescope Ordered.factor Ordered.decompose Ordered.same_color Ordered.failure Ordered.cauchy Ordered.color_variance Ordered.color_pair Ordered.lattice_rule Ordered.paired_sum Ordered.ordered Ordered.ordered_lattice Ordered.bernoulli_variance Ordered.force_cost Ordered.force_step Ordered.force_motion Ordered.force_region Ordered.ordering Ordered.closed_exterior Ordered.allowed_order Ordered.poincare Ordered.finite_box Ordered.boxed_small BoxTransfer.distribution BoxTransfer.average BoxTransfer.grants BoxTransfer.variance_eq BoxTransfer.term_eq BoxTransfer.all_terms BoxTransfer.energy_le BoxTransfer.transfer BoxTransfer.support_bound BoxTransfer.gap_bound BoxTransfer.positive_of_boxes Unpin.restricted_energy Unpin.motion Unpin.unpin Unpin.opened_cost Unpin.weighted Unpin.to_full Unpin.accessible Unpin.bill_bound Unpin.congestion Unpin.compare_site Unpin.compare_rules Unpin.first_entrance Unpin.grant_of_touch Unpin.connection Unpin.quiet Unpin.ordered_cost Unpin.pinned_cost Unpin.full_cost Unpin.marginal_var Unpin.marginal_energy Unpin.test_box Unpin.rate_pos Unpin.certified_box Unpin.gap_of_tests Unpin.uniform_gap Links.capacity Links.overlap Links.ranked Links.early Links.clipped Links.earlier Links.side Links.linksAt_local Links.budget_sum Links.earlier_test Links.ordinary_test Links.parts Links.support Links.rare Links.start_open Links.preserved Links.chain Links.enter Links.radial_tests Links.boxes Links.gap_from_links Links.large_clip Links.combine Links.prob_mark Links.union_bound Links.polynomial Links.fit Links.links_of_S1 Links.local_uniqueness_gap Links.pinned_source".split())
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
