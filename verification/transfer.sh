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
for m in PinnedSource Percolation Permission Vanishing Variational ZeroGap Resampling ProductLaw Averaging Orthogonality Colors Pairing OrderedBound BinaryLaw Forcing Radial BoxMoves FiniteBox BoxLaw ShiftPaths Restriction EnergyBound InfiniteTransfer; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("palette_size separate error_bound comparison finite_clusters finite_permissions permissions_ae measurable_finite measurable_allowed mean_tends_zero finite_energy energy_nonneg test_var test_energy trial zero_gap".split())
exact = set("BoxTransfer.distribution BoxTransfer.average BoxTransfer.grants BoxTransfer.variance_eq BoxTransfer.term_eq BoxTransfer.all_terms BoxTransfer.energy_le BoxTransfer.transfer BoxTransfer.support_bound BoxTransfer.gap_bound BoxTransfer.positive_of_boxes Ordered.mass_sum Ordered.station Ordered.telescope Ordered.factor Ordered.decompose Ordered.same_color Ordered.failure Ordered.cauchy Ordered.color_variance Ordered.color_pair Ordered.lattice_rule Ordered.paired_sum Ordered.ordered Ordered.ordered_lattice Ordered.bernoulli_variance Ordered.force_cost Ordered.force_step Ordered.force_motion Ordered.force_region Ordered.ordering Ordered.closed_exterior Ordered.allowed_order Ordered.poincare Ordered.finite_box Ordered.boxed_small".split())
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
