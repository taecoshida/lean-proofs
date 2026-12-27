#!/usr/bin/env bash
# Run from a fresh checkout with elan, Bash and Python 3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
lean --version
git clone --no-checkout https://github.com/taecoshida/line-sum-palomar.git "$work/lr"
cd "$work/lr"
git checkout --detach fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf
lake exe cache get
lake build GSharp GFullTileConcrete
export LEAN_PATH="$work"
cp "$root/direct/"*.lean "$work/"
for m in Separate DirectTensor QAddresses AddressSigns DirectLayer DirectMatch DirectGlue ShortCircuit ShortSeparate SlotSigns SlotProbes SlotOverlap ShortValues ShortSpan LemmaEight; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("GQ.Direct.hr_sign GQ.Direct.hv_sign GQ.Direct.vmeet_flip GQ.Direct.layer_circuit GQ.Direct.layer_magnitudes GQ.Direct.separated_layer_circuit GQ.Direct.GlueData.matched GQ.Direct.GlueData.assemble GQ.Direct.concrete_fsep GQ.Direct.concrete_hsep GQ.Direct.route_match GQ.Direct.concrete_probe GQ.Direct.concrete_overlap GQ.Direct.concrete_F_values GQ.Direct.concrete_H_values GQ.Direct.concrete_attain GQ.Direct.concrete_row_span GQ.Direct.concrete_var_span GQ.Direct.concrete_wire_span GQ.Direct.concrete_scale GQ.Direct.direct_realization GQ.Direct.lemma_eight GQ.Direct.direct_growth GQ.Direct.direct_lower".split())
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
