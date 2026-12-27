#!/usr/bin/env bash
# Run from a fresh checkout with elan, Bash and Python 3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd "$root/kochen-specker-s3-6"
lean --version
lake exe cache get
lake build PHYSICS_NOGO_C01_LEAN_R2_MAIN
export LEAN_PATH="$work"
cp "$root/enumerate/"*.lean "$work/"
for m in FiniteSearch LocalSearch FirstColor FirstFixed FirstTable GlueRules CosetLists CosetRules FirstSuccess CheckSearch; do
  lake env lean -DwarningAsError=true -R "$work" -o "$work/$m.olean" "$work/$m.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'PY'
from pathlib import Path
import re, sys
needed = set("KSProbe.Search.earliest KSProbe.Search.first_ok KSProbe.Search.complete KSProbe.Search.pick_ok KSProbe.Search.start_ok KSProbe.Search.next_ok KSProbe.Search.Frame.main KSProbe.Search.Frame.agree KSProbe.Search.read_eq KSProbe.Search.global KSProbe.Search.translate KSProbe.Search.Orbits.tableAt KSProbe.Search.Orbits.pred_ok KSProbe.Search.Rules.up_ok KSProbe.Search.Rules.frame KSProbe.Search.Rules.glue KSProbe.Search.lengths KSProbe.Search.listing_exists KSProbe.Search.orbits KSProbe.Search.one_fixed KSProbe.Search.common_fixed KSProbe.Search.rules KSProbe.Search.enumerated KSProbe.Search.direction_coloring KSProbe.Search.prefix_rejected KSProbe.Search.first_assignment KSProbe.T1Statement".split())
core = set("KSProbe.Search.earliest KSProbe.Search.first_ok KSProbe.Search.complete KSProbe.Search.pick_ok KSProbe.Search.start_ok KSProbe.Search.next_ok KSProbe.Search.Frame.main KSProbe.Search.Frame.agree KSProbe.Search.read_eq KSProbe.Search.global KSProbe.Search.translate KSProbe.Search.Orbits.tableAt KSProbe.Search.Orbits.pred_ok KSProbe.Search.Rules.up_ok KSProbe.Search.Rules.frame KSProbe.Search.Rules.glue KSProbe.Search.prefix_rejected KSProbe.Search.first_assignment".split())
log = Path(sys.argv[1]).read_text()
if "Verified the deterministic recursion and the direction proof." not in log:
    raise SystemExit("Missing dependency check")
for line in log.splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if m:
        allowed = {"propext","Quot.sound"}
        if m[1] not in core:
            allowed.add("Classical.choice")
        if set(m[2].split(", ")) - allowed:
            raise SystemExit(line)
        needed.discard(m[1])
    n = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
    if n:
        needed.discard(n[1])
if needed:
    raise SystemExit("No axiom report for " + str(needed))
print("All requested declarations passed the axiom check.")
PY
