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
cp "$root/companions/homology-deck/"*.lean "$work/"
cp "$root/universal/"*.lean "$work/"
cp "$root/long/"*.lean "$work/"
for m in Base Topology Deck Cut Assembly Switch Star Pivot Digits Readout Packing Masks Blueprint Torsion Hidden Circuit Trace Inventory Geometry Rational Converse CellMatrix Threshold Bridge Sites Verify RawColumns CochainCut Retained SealTest ShortPositions ShortChords MissingChords CycleFaces SpokeChain ClosingValue ShortTest DigitCounts CycleSymmetry CyclicDeck FreshPlaces FreshEdges FreshFaces FreshTrace FreshTest FreshSymmetry FullCyclic; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set()
exact = set("OB.Rim.Long.board OB.Rim.Long.last_step OB.Rim.Long.double_val OB.Rim.Long.unique OB.Rim.Long.trace_sum OB.Rim.Long.verify OB.Rim.Long.sliced OB.Rim.Long.inactive OB.Rim.Long.other OB.Rim.Long.long_layout OB.Rim.Long.common_cyclic OB.Rim.realized OB.Rim.solve OB.Rim.Seal.readable OB.Rim.Edges.bij OB.Rim.Edges.restrict OB.Rim.Edges.certify OB.Rim.Edges.complement_perm OB.Rim.Short.prior OB.Rim.Short.size OB.Rim.Short.net OB.Rim.Short.finish OB.Rim.Short.empty_bridge OB.Rim.Short.doubling OB.Rim.Short.cell_zero OB.Rim.Short.forced OB.Rim.Short.rim_sum OB.Rim.Short.compute OB.Rim.Short.checked OB.Rim.Short.tree_result OB.Rim.Short.special_match OB.Rim.Short.inactive OB.Rim.Short.other OB.Rim.Short.common_cyclic OB.Rim.Short.exponential OB.Rim.Short.unbounded".split())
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
