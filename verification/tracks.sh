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
cp "$root/tracks/"*.lean "$work/"
for m in Wide Ports Propagation TopCount Switched Rational Family EndColors RealizationV3 Groups GramBound Lattice Torsion Shape Entropy Room Minima Uniform Normalize FlexibleLines FlexibleTrack Avoidance TrackInputs SpaceEstimates UniformTrack ProgramSpace; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set()
exact = set("HomotopyTypes.rational_acyclic HomotopyTypes.Blocks.exchange_track HomotopyTypes.Blocks.realization_v3 HomotopyTypes.Blocks.blocks_v3 HomotopyTypes.Blocks.central_groups TorsionBound.index_bound TorsionBound.torsion_representatives HomotopyTypes.torsion_square HomotopyTypes.torsion_upper VertexCost.inverse VertexCost.inverse_phi VertexCost.entropy VertexCost.capacity VertexCost.minima VertexCost.vertex_lower_aux VertexCost.absolute_upper VertexCost.two_sided VertexCost.uniform_cost VertexCost.rho_formula VertexCost.relative VertexCost.sup_ratio VertexCost.large_groups Registers.avoid_sparse Registers.avoid_dense Registers.shift_two Registers.prime Registers.sparse Registers.dense Registers.uniform Registers.capacity Registers.positive Registers.program_space".split())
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
