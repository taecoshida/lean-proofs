#!/usr/bin/env bash
# Run from a clean clone with elan, Python 3 and git on PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export LC_ALL=C.UTF-8
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
check () {
    local log="$work/$1.log"
    grep -F 'depends on axioms' "$log"
    if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|uses .sorry.' "$log"; then exit 1; fi
}
audit () {
    local project=$1 target=$2
    shift 2
    ( cd "$project"
      if [[ "$project" != "$root/kronecker-height" ]]; then lake exe cache get; fi
      lake build "$target"
      echo "import $target" > "$work/Audit.lean"
      for name in "$@"; do echo "#print axioms $name" >> "$work/Audit.lean"; done
      lake env lean "$work/Audit.lean" | tee "$work/audit.log"
      check audit
    )
}
lean --version
case "${1:-all}" in
  all)
    for name in topology pte line-sum hia deck original ks kronecker; do
      bash "$root/verification/replay.sh" "$name"
    done ;;
  topology)
    cd "$root/homotopy-types"
    audit "$PWD" Solution SimplicialRealization.realization_all_dimensions \
        SimplicialRealization.many_homology_groups SimplicialRealization.realization_many_blocks \
        SimplicialRealization.finite_abelian_groups_fixed_dimension
    export LEAN_PATH="$work"
    cp "$root/supplements/"*.lean "$root/dedekind/"*.lean "$root/connection/"*.lean "$root/comparison/"*.lean "$root/singular/"*.lean "$work/"
    for unit in Counting Ratio TheoremT ZLogLog TopologyBridge Chains LowDegree Families Estimate Asymptotic CountingResult Stars Nerve Carriers Transport Tuples Simplices Uniform Geometry Compare Invariance TheoremTFinal SingularFrame Integral Quotients Fill Boxes Mesh Universal Subdivision Small Polyhedron HomologyComparison Statement PinnedSource Profiles RankGap; do
      f="$work/$unit.lean"
      lake env lean -R "$work" -o "${f%.lean}.olean" "$f" | tee "$work/proof.log"
      check proof
      case "$unit" in
        TheoremTFinal|HomologyComparison|Statement)
          sed -n "/depends on axioms/p" "$work/proof.log" >> "$work/theorem-T.log" ;;
      esac
    done
    python3 - "$work/theorem-T.log" <<'PYTHON'
from pathlib import Path
import re, sys
expected = {"propext", "Classical.choice", "Quot.sound"}
required = {"order_invariant", "theorem_T", "integral_comparison", "comparison",
            "theorem_T_via_singular", "paper_via_singular", "paper_via_vietoris"}
for line in Path(sys.argv[1]).read_text().splitlines():
    match = re.fullmatch(r"'VertexCounting\.(\w+)' depends on axioms: \[(.*)\]", line)
    if not match or not set(match[2].split(", ")).issubset(expected):
        raise SystemExit("Unexpected axiom report: " + line)
    required.discard(match[1])
if required:
    raise SystemExit(f"Missing axiom reports: {sorted(required)}")
print("Theorem T: both proofs and the original singular comparison checked.")
PYTHON
    ;;
  pte)
    cd "$root/pte-eleven"
    audit "$PWD" Solution PteEleven.dyadic_minimum PteEleven.triadic_minimum \
        PteEleven.minima_at_five_and_seven PteEleven.integer_divisibility
    lake env lean ../local-minima/LargePrimeWitnesses.lean | tee "$work/large.log"
    check large ;;
  kronecker)
    audit "$root/kronecker-height" Solution KroneckerHeight.exact_extremal_height \
        KroneckerHeight.square_height_spectrum ;;
  ks)
    audit "$root/kochen-specker-s3-6" PHYSICS_NOGO_C01_LEAN_R2_CHECKS \
        KSProbe.T1_full KSProbe.T1_full_explicit ;;
  hia)
    cd "$root/companions/line-sum-hia"
    lake build
    lake env lean HexMin/Audit.lean | tee "$work/hia.log"
    check hia ;;
  line-sum)
    git clone --no-checkout https://github.com/taecoshida/line-sum-palomar.git "$work/lr"
    cd "$work/lr"
    git checkout --detach fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf
    audit "$PWD" LRSolution LRPalomar.threshold_and_growth_D6 LRPalomar.ternary_sparse_dimension
    lake build GSupportLower
    lake env lean "$root/critical-support/CriticalSupport.lean" | tee "$work/critical.log"
    check critical ;;
  deck|original)
    cd "$root/homotopy-types"
    lake exe cache get
    export LEAN="$(elan which lean)"
    export MATHLIB="$PWD/.lake/packages/mathlib"
    export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
    for dir in "$PWD"/.lake/packages/*; do
      export LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
    done
    if [[ "$1" == deck ]]; then
      cp -R "$root/companions/homology-deck" "$work/deck"
      cd "$work/deck"
      bash replay.sh | tee "$work/deck.log"
      check deck
    else
      git clone --no-checkout https://github.com/taecoshida/mathematical-discoveries.git "$work/archive"
      git -C "$work/archive" checkout --detach 550708b0664a3758145c89a4d990b0cf3b3c3c8b
      mkdir -p "$work/mathlib/.lake/packages"
      ln -s "$MATHLIB/.lake/build" "$work/mathlib/.lake/build"
      cp "$MATHLIB/lean-toolchain" "$MATHLIB/lake-manifest.json" "$work/mathlib/"
      for dir in "$PWD"/.lake/packages/*; do
        if [[ "$dir" != "$MATHLIB" ]]; then ln -s "$dir" "$work/mathlib/.lake/packages/"; fi
      done
      export MATHLIB="$work/mathlib"
      cd "$work/archive/results/2026-12-21-line-sum-universality/lean"
      sha256sum -c SHA256SUMS
      bash replay.sh | tee "$work/original.log"
      python3 audit_log.py "$work/original.log"
      check original
    fi ;;
  *) echo "Unknown suite $1" >&2; exit 2 ;;
esac
