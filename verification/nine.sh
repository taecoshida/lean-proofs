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
cp "$root/nine/"*.lean "$work/"
for m in Base Topology Deck Cut Assembly Star Rational Converse Labels OrderTypes NineData NineMatrix NineChecks TwoColumns NineCards Replacement NineResult; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("NineDeck.Case1.visible NineDeck.Case2.col_ok NineDeck.Case2.cover NineDeck.Case2.inv_ok NineDeck.Case2.visible NineDeck.To2.correspondence NineDeck.cyclic NineDeck.different NineDeck.distinct_types NineDeck.elementary NineDeck.equal_order NineDeck.fixed_order_exchange NineDeck.labelled_difference NineDeck.nonisomorphic NineDeck.one_exchange NineDeck.pairReadable NineDeck.readable NineDeck.same_deck OB.OrderTypes.distinguish OB.OrderTypes.from_layout OB.OrderTypes.kills OB.OrderTypes.mono OB.OrderTypes.same_order OB.OrderTypes.size OB.face_test OB.labelled OB.recover".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        needed.discard(m[1])
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
