#!/bin/bash
# Full verification of PHYSICS-NOGO-C01-LEAN-001 R2.  Run in the folder with the sources.
# Needs Lean 4.37.1 in PATH.  Writes BUILD_LOG.txt and CHECKER_LOG.txt.
set -u
fail=0
B=BUILD_LOG.txt; C=CHECKER_LOG.txt
{ echo "started: $(date)"; echo "\$ lean --version"; lean --version; lake --version
  echo "\$ lake exe cache get"; lake exe cache get 2>&1 | tr '\r' '\n' | grep -v "Downloaded:" | tail -4
  echo "mathlib commit: $(git -C .lake/packages/mathlib rev-parse HEAD)"
  echo "\$ lake build"; lake build 2>&1; r=$?; echo "lake build exit code: $r"; echo "finished: $(date)"; } > $B
grep -q "lake build exit code: 0" $B || fail=1
{ echo "== forbidden words in code (comments removed); expected: none"
  python3 -I - <<'P'
import re, glob
bad = 0
for f in sorted(glob.glob('PHYSICS*.lean')):
    t = open(f).read()
    t = re.sub(r'/-.*?-/', '', t, flags=re.S); t = re.sub(r'--.*', '', t)
    for w in re.findall(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern|opaque)\b', t):
        print(f, w); bad += 1
print('found:', bad)
P
  echo; echo "== axioms used (from the build log)"
  grep -o "'KSProbe[^']*' depends on axioms.*" $B
  echo "lines mentioning sorryAx/ofReduceBool/trustCompiler: $(grep -c 'sorryAx\|ofReduceBool\|trustCompiler' $B)"
  echo; echo "== leanchecker (replay through the Lean kernel)"
  for m in R1_STATEMENT R1_LOCAL R1_TREE R1_CHECKS R2_HEIGHT R2_COSETTREE R2_MAIN R2_CHECKS; do
    lake env leanchecker PHYSICS_NOGO_C01_LEAN_$m; r=$?; echo "$m exit=$r"; done
  echo; echo "== nanoda (independent kernel)"; nanoda_bin --help 2>/dev/null | head -1
  N="KSProbe.T1_full KSProbe.T1_full_explicit KSProbe.T1_elementary KSProbe.isKS_Gam KSProbe.arithmeticTree_coset KSProbe.cosetGraph_isTree KSProbe.exists_intAt KSProbe.height_claim KSProbe.height_zero_claim KSProbe.neighbors_distinct KSProbe.old_neighbors_iff KSProbe.edgeGroup_root KSProbe.isKS_iff_kleinFour KSProbe.Checks.not_mem KSProbe.Checks.const_not_coloring KSProbe.Checks.lemma_4_7_needs_hypothesis KSProbe.Checks2.S30_not_colorable KSProbe.Checks2.all_directions_not_colorable KSProbe.Checks2.S36_ne_S30 KSProbe.Checks2.not_all_higher KSProbe.Checks2.not_always_lower KSProbe.Checks2.not_two_lower KSProbe.Checks2.descent_needs_nine KSProbe.Checks2.z_fixes_no_old KSProbe.Checks2.wrongGraph_not_isTree"
  echo "exported theorems: $(echo $N | wc -w)"; echo "$N" | tr ' ' '\n'
  T=$(mktemp -d)
  lake env leanexport PHYSICS_NOGO_C01_LEAN_R2_CHECKS -- $N > $T/export.ndjson; echo "leanexport exit=$?"
  echo "export sha256: $(sha256sum < $T/export.ndjson | cut -d' ' -f1)"
  cat > $T/config.json <<J
{"export_file_path": "$T/export.ndjson", "use_stdin": false, "num_threads": 2, "stack_size_bytes": 1073741824,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
J
  nanoda_bin $T/config.json; echo "nanoda exit=$?"
  rm -r "$T"; echo "finished: $(date)"; } > $C 2>&1
grep -q "^found: 0" $C || fail=1
grep -q "trustCompiler: 0" $C || fail=1
[ "$(grep -c '^R._[A-Z0-9]* exit=0' $C)" = 8 ] || fail=1
grep -q "^nanoda exit=0" $C || fail=1
[ $fail = 0 ] && echo "ALL CHECKS PASSED" | tee -a $C || { echo "SOME CHECK FAILED" | tee -a $C; exit 1; }
