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
lake build D6Main GSharp D16Threshold
export LEAN_PATH="$work"
cp "$root/alphabet/"*.lean "$work/"
for m in Present MoreSymbols SparseBound TernaryPhase TernaryTheta AllThresholds; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("presented transfer sparse_bound theorem_nine binary_both fg_iff_incidence_D16 binary_coker_classification ternary_separation ternary_strict ternary_theta theorem_one".split())
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        if set(m[2].split(", ")) - {"Classical.choice","propext","Quot.sound"}:
            raise SystemExit(line)
        needed.discard(m[1].split(".")[-1])
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
