# Rebuilding the Hexagon proofs

The working snapshot uses Lean 4.37.1. Use a fresh checkout with Git, Bash, Python 3, elan and standard Linux tools available. Install the toolchain with `elan toolchain install leanprover/lean4:v4.37.1`. The first run fetches the pinned Mathlib dependencies and their build caches. Project proof files are built from source. Run the commands from the repository root.

## Theorem 1.1 at the CI commit

To reproduce [the combined CI run](https://github.com/taecoshida/lean-proofs/actions/runs/52113851928) in a fresh clone, run

```sh
git clone https://github.com/taecoshida/lean-proofs.git theorem-t-ci
cd theorem-t-ci
git fetch origin 6a3a3fd51ff6d858e1929b5fcf0b797beefd15aa
git switch --detach 6a3a3fd51ff6d858e1929b5fcf0b797beefd15aa
bash verification/counting.sh topology
```

At this commit, `verification/replay.sh topology` stops after the supplements. Only the command above reaches [singular/Statement.lean](https://github.com/taecoshida/lean-proofs/blob/6a3a3fd51ff6d858e1929b5fcf0b797beefd15aa/singular/Statement.lean) and checks both `paper_via_singular` and `paper_via_vietoris`. The script rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.

## Default branch

In a separate checkout of the default branch, the same CI script is named `verification/replay.sh`. Run these commands from that checkout, not from the detached CI commit.

```sh
bash verification/replay.sh topology
bash verification/replay.sh all
bash verification/extra.sh
```

The first command includes Theorem 1.1 and the new standalone profile, gap and lattice lemmas. The second command runs all suites of the original replay script. The third command separately compiles the [exchange and uniform vertex results](../exchange/) and checks 23 declarations. [Verified on GitHub](https://github.com/taecoshida/lean-proofs/actions/runs/52118748383/job/161158448210). Each suite can also be selected individually. [The manual workflow](../.github/workflows/hexagon-suite.yml) uses fresh standard Linux runners.

| Suite | Proof input | Checks |
|---|---|---|
| topology | [homotopy-types](../homotopy-types/) and [supplements](../supplements/), [Dedekind bound](../dedekind/), [counting](../connection/), [Vietoris comparison](../comparison/), [singular comparison and statement](../singular/) | Build Solution, then compile the extra declarations and query their axioms |
| kronecker | [kronecker-height](../kronecker-height/) | Both main statements |
| pte | [pte-eleven](../pte-eleven/) and [local-minima](../local-minima/) | Minima, integer divisibility and additional witnesses |
| ks | [kochen-specker-s3-6](../kochen-specker-s3-6/) | R2 checks and the two versions of the main statement |
| line-sum | [pinned line-sum project](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf) plus [critical support](../critical-support/) | LRSolution and the critical support bound |
| hia | [line-sum-hia](../companions/line-sum-hia/) | Least dimension and auxiliary checks |
| original | [pinned original archive](https://github.com/taecoshida/mathematical-discoveries/tree/550708b0664a3758145c89a4d990b0cf3b3c3c8b/results/2026-12-21-line-sum-universality/lean) | Verify source hashes, build 161 modules, run the original audit |
| deck | [homology-deck](../companions/homology-deck/) | Rebuild 26 files in dependency order, including Verify.lean |

The [eight-suite run](https://github.com/taecoshida/lean-proofs/actions/runs/52106074551) used the first version of the replay script. The [extended topology rerun](https://github.com/taecoshida/lean-proofs/actions/runs/52107373497) also checks the Dedekind estimate and its application. The [open-star run](https://github.com/taecoshida/lean-proofs/actions/runs/52108460531) adds the geometry of intersections and their acyclicity.

The [unconditional Theorem T run](https://github.com/taecoshida/lean-proofs/actions/runs/52111533762/job/161135452124) rebuilt the realization, counting, comparison and final theorem from source. Its verification branch uses the name `verification/counting.sh` for this version of the replay script. The final declaration is `VertexCounting.theorem_T`.

To verify the accompanying source files, run `sha256sum -c verification/SHA256SUMS` from the repository root. This list includes the original realization modules, their project configuration, and both comparison proofs.

The [combined rebuild](https://github.com/taecoshida/lean-proofs/actions/runs/52113851928/job/161142793170) uses the same topology sources as this snapshot. The tested script is [verification/counting.sh](https://github.com/taecoshida/lean-proofs/blob/6a3a3fd51ff6d858e1929b5fcf0b797beefd15aa/verification/counting.sh) on the verification branch. Its contents are identical to the current `verification/replay.sh`. The script requires the axiom reports for seven key declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`. In particular it checks the new `comparison` proof and both versions of the explicit [paper statement](../singular/Statement.lean).

The [recorded checks](checks.json) list the selected declarations and their transitive axiom reports from the successful project builds. A hypothesis quantified in a theorem statement does not appear in `#print axioms`. The original reduction takes `Comparison` as an input. The proof in `singular/HomologyComparison.lean` supplies it. Both final declarations have no additional premises. The earlier deck project exposes `VPlan` and `UPlan`. The later [common deck constructions](../multi/) discharge the geometric requirements by a different proof. For the pinned-source theorem see the [remaining local uniqueness estimate](../density/) and the [alternative finite test](../seeds/). The [scope table](../README.md#hexagon) identifies open work. Challenge files are separate statement templates. The checks use the proof implementations.

The original manuscripts are preserved in the [versioned archive](https://github.com/taecoshida/mathematical-discoveries/tree/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon). Source and PDF integrity are tested separately there.

## Additional proofs across the nine preprints

[Download the extension checks](extension-checks.json) to look up the declarations, the files requesting the checks, the axioms reported by Lean, the exact build commits and the jobs below. The 47 suites in that index cover 490 Lean files. The index lists 876 distinct names, including definitions and auxiliary results. Axiom reports do not show mathematical premises. See the [scope table](../README.md#hexagon) for the precise scope of each formalization.

The original replay script predates these extensions. Each row below links to a clean build of the indicated extension and its dependencies. The final column links to the build record on the verification branch. Only the proof sources, documentation and local replay scripts are included here.

| Directory | Lean files | Script | Clean build |
|---|---:|---|---|
| [exchange](../exchange/) | 19 | [verification/extra.sh](extra.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52118748383/job/161158448210) |
| [magnitudes](../magnitudes/) | 15 | [verification/magnitudes.sh](magnitudes.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52120621518/job/161164403236) |
| [obstructions](../obstructions/) | 9 | [verification/obstructions.sh](obstructions.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52121771309/job/161168069367) |
| [prescribed](../prescribed/) | 9 | [verification/prescribed.sh](prescribed.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52122991936/job/161171982829) |
| [fixed](../fixed/) | 19 | [verification/fixed.sh](fixed.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52124913671/job/161178117068) |
| [kalai](../kalai/) | 13 | [verification/kalai.sh](kalai.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52126359523/job/161182733651) |
| [layers](../layers/) | 12 | [verification/layers.sh](layers.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52127973254/job/161187866822) |
| [extrema](../extrema/) | 6 | [verification/extrema.sh](extrema.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52128650525/job/161190033950) |
| [pins](../pins/) | 5 | [verification/pins.sh](pins.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52129194378/job/161191789157) |
| [lifting](../lifting/) | 3 | [verification/lifting.sh](lifting.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52129794557/job/161193691801) |
| [newman](../newman/) | 8 | [verification/newman.sh](newman.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52130688123/job/161196581832) |
| [removal](../removal/) | 7 | [verification/removal.sh](removal.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52131602414/job/161199538131) |
| [seven](../seven/) | 5 | [verification/seven.sh](seven.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52132799837/job/161203365939) |
| [projections](../projections/) | 5 | [verification/projections.sh](projections.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52133311007/job/161205009778) |
| [alphabet](../alphabet/) | 6 | [verification/alphabet.sh](alphabet.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52134180738/job/161207805215) |
| [slots](../slots/) | 10 | [verification/slots.sh](slots.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52136654346/job/161215731547) |
| [simultaneous](../simultaneous/) | 19 | [verification/simultaneous.sh](simultaneous.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52139697438/job/161225513667) |
| [ordered](../ordered/) | 12 | [verification/ordered.sh](ordered.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52141059475/job/161229890265) |
| [transfer](../transfer/) | 5 | [verification/transfer.sh](transfer.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52141828473/job/161232343538) |
| [direct](../direct/) | 15 | [verification/direct.sh](direct.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52142747859/job/161235277002) |
| [directions](../directions/) | 10 | [verification/directions.sh](directions.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52144070444/job/161239492175) |
| [nibble](../nibble/) | 16 | [verification/nibble.sh](nibble.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52146071372/job/161245884513) |
| [assembly](../assembly/) | 4 | [verification/assembly.sh](assembly.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52146574022/job/161247509795) |
| [powers](../powers/) | 14 | [verification/powers.sh](powers.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52147766380/job/161251337958) |
| [tracks](../tracks/) | 7 | [verification/tracks.sh](tracks.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52148497835/job/161253675651) |
| [unpin](../unpin/) | 11 | [verification/unpin.sh](unpin.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52149887704/job/161258101242) |
| [links](../links/) | 16 | [verification/links.sh](links.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52151044959/job/161261793396) |
| [bruhat](../bruhat/) | 22 | [verification/bruhat.sh](bruhat.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52154382424/job/161272543319) |
| [hamilton](../hamilton/) | 7 | [verification/hamilton.sh](hamilton.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52154742681/job/161273693824) |
| [descent](../descent/) | 9 | [verification/descent.sh](descent.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52155636036/job/161276539287) |
| [familycost](../familycost/) | 7 | [verification/familycost.sh](familycost.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52156677338/job/161279853155) |
| [eight](../eight/) | 5 | [verification/eight.sh](eight.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52157490164/job/161282438122) |
| [nine](../nine/) | 9 | [verification/nine.sh](nine.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52158237964/job/161284805397) |
| [enumerate](../enumerate/) | 10 | [verification/enumerate.sh](enumerate.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52159348562/job/161288370244) |
| [bernoulli](../bernoulli/) | 8 | [verification/bernoulli.sh](bernoulli.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52167933067/job/161315954587) |
| [program](../program/) | 8 | [verification/program.sh](program.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52168806278/job/161318780881) |
| [universal](../universal/) | 14 | [verification/universal.sh](universal.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52170758082/job/161325103078) |
| [long](../long/) | 7 | [verification/long.sh](long.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52171303585/job/161326809634) |
| [multi](../multi/) | 17 | [verification/multi.sh](multi.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52173498160/job/161333868101) |
| [panel](../panel/) | 5 | [verification/panel.sh](panel.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52175033476/job/161338876662) |
| [wire](../wire/) | 9 | [verification/wire.sh](wire.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52175411931/job/161340140194) |
| [schedule](../schedule/) | 12 | [verification/schedule.sh](schedule.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52176677697/job/161344251193) |
| [kernel](../kernel/) | 4 | [verification/kernel.sh](kernel.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52177030711/job/161345391813) |
| [merger](../merger/) | 8 | [verification/merger.sh](merger.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52178319492/job/161349542238) |
| [density](../density/) | 9 | [verification/density.sh](density.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52179276987/job/161352578573) |
| [seeds](../seeds/) | 12 | [verification/seeds.sh](seeds.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52181959745/job/161361303152) |
| [shore](../shore/) | 28 | [verification/shore.sh](shore.sh) | [Pass](https://github.com/taecoshida/lean-proofs/actions/runs/52199662335/job/161418287410) |

To rebuild all extensions in a fresh checkout, run the following from the repository root. Individual scripts can also be run separately.

```bash
set -euo pipefail
sha256sum -c verification/SHA256SUMS --quiet
for s in extra magnitudes obstructions prescribed fixed kalai layers extrema pins lifting newman removal seven projections alphabet slots simultaneous ordered transfer direct directions nibble assembly powers tracks unpin links bruhat hamilton descent familycost eight nine enumerate bernoulli program universal long multi panel wire schedule kernel merger density seeds shore; do
  bash "verification/$s.sh"
done
```

## Full pinned-source theorem

[Source snapshot](https://github.com/taecoshida/lean-proofs/tree/8d1852c504878a0e2e5295384e2ead429bdfee87) · [Proof guide](../shore/) · [GitHub clean build](https://github.com/taecoshida/lean-proofs/actions/runs/52199662335/job/161418287410)

The [final Lean statement](../shore/PinnedGap.lean) has both implications of Hexagon 2612.09049v1 with the paper's own assumptions. It covers every strictly supercritical p < 1. An alternative proof controls connections through an enlarged window and uses density lifting. The earlier local uniqueness implication and the test at width 16r remain useful sufficient conditions.

Run `bash verification/shore.sh` to compile all 115 project modules. This checks 214 distinct declarations, including 36 in the 28 new files. The external replay below covers the same 214 declarations and their dependencies, including the original four checks from the pinned-source supplement.

```bash
bash verification/recheck-three.sh shore
```

On 28 December 2026 the local export contained 209 requested theorems and 5 requested definitions, including `Shore.pinned_gap` and `Shore.uniform_bound`. Its only axioms were `propext`, `Classical.choice` and `Quot.sound`. Both Lean 4.37.1's `leanchecker --from-export` and nanoda accepted the export. The negative control with no axioms permitted failed as expected. The local export had 213,005,529 bytes and SHA-256 `dfac7783cb9c576f7375ec15996c8a12b56b693e2f8e86f976f6b01386ec8fc6`. Generated names can differ across machines.

## Replaying the three December extensions

This historical replay predates [the full pinned-source proof](#full-pinned-source-theorem).

[Proof sources on main](https://github.com/taecoshida/lean-proofs/tree/faa178321f2143bca91c049853d5785d4188a863) · [Declaration index](extension-checks.json) · [Replay script](recheck-three.sh)

Twelve clean builds linked above cover 113 new Lean files. The three final builds also compile the preceding dependencies of each result. The table counts the new files and the requested declarations only. The exported terms include their transitive dependencies.

| Paper | New files | Theorems | Definitions | Last module | Scope |
|---|---:|---:|---:|---|---|
| [08098v1](../schedule/) | 38 | 60 | 1 | [AllSubsets](../kernel/AllSubsets.lean) | [C1–C3](../schedule/CompleteFamily.lean), including all subsets at positive deficit. The tracks are [constructed](../schedule/AllTracks.lean). |
| [09051v1](../multi/) | 38 | 56 | 8 | [CommonFamily](../multi/CommonFamily.lean) | All three main statements. The simultaneous bound improves to 1 + 5s + 9B. Both [cyclic](../long/FullCyclic.lean) [ranges](../universal/CyclicDeck.lean) are included. |
| [09049v1](../seeds/) | 37 | 67 | 4 | [FiniteCrossing](../seeds/FiniteCrossing.lean) | Zero gap at θ = 0, the [high-density bound](../bernoulli/BlockGap.lean) and [lifting to larger densities](../density/UniformLift.lean) are unconditional. The seed suite stops at a conditional criterion. The [subsequent proof](../shore/) obtains the full result. |

For 09049, one route is to bound the chance that two large open clusters in a box fail to connect in the doubled box. The [sufficient inequality](../merger/Merger.lean) only requires one center and a dimension-dependent threshold at arbitrarily large scales. A sequence of densities tending to the critical point from above suffices. [OrdinaryEstimate](../density/OrdinaryEstimate.lean) translates a published estimate into this requirement. Its proof takes the estimate as a hypothesis.

Another route uses an [increasing connection event](../seeds/SeedSpan.lean) for a fixed group of small boxes. The [two-arm bound](../seeds/IntervalArms.lean) is proved in Lean. The [finite criterion](../seeds/SeedCriterion.lean) needs a sufficiently high probability of connections at a lower density. The [wider connection criterion](../shore/Wide.lean) can now be applied using [a proved probability bound](../shore/ConnectionScale.lean).

### Local proof replay on 28 December 2026

Lean 4.37.1 (Linux x86-64) exported three lists using leanexport 3.1.0. On each export, [the inventory check](recheck_three.py) found every requested name and exactly the three axioms `propext`, `Classical.choice` and `Quot.sound`. Lean's `leanchecker --from-export` accepted the proofs starting from an empty kernel environment. A second implementation, nanoda 0.4.31, accepted each export with the same three axioms permitted. With an empty allowlist it rejected each export at `propext`.

| Suite | Bytes | SHA-256 of the local export |
|---|---:|---|
| kernel | 400,126,563 | `1ba69bb0f2d1ec52593433cdfc965e284208eb1a5adb481a95bb67f259e89ea8` |
| multi | 217,926,935 | `caf324ed32e1192c6db37cceba9120978006999d771ecc07808ca1e6178591af` |
| seeds | 205,100,543 | `480d1c8a196fb08501adbb3f47719921e0a101318a5e504d5492c7553304a11d` |

The hashes identify the files checked locally. Fresh names and build paths may affect serialization. To reproduce the checks, run the following from the repository root with the complete Lean toolchain. The export for each suite is held in a temporary directory and removed on exit.

```bash
set -euo pipefail
for suite in kernel multi seeds; do
  bash verification/recheck-three.sh "$suite"
done
```

## Replaying Theorem T from an empty kernel environment

[Source snapshot](https://github.com/taecoshida/lean-proofs/tree/f92f904a4579bab13044c6495d18a524d35adf85) · [Theorem 1.1](../singular/Statement.lean) · [Original comparison](../singular/HomologyComparison.lean)

The GitHub build above recompiles the project. A separate local check on 27 December 2026 used Lean 4.37.1 to export six declarations and their transitive dependencies. The two proofs share the counting and realization results and some chain constructions. The check covers the proof terms, with the interpretation of the formal statement documented in [the comparison notes](../singular/README.md).

| Check | Local result |
|---|---|
| Export | All six named theorems present, 24,140 theorem records including dependencies |
| Axiom declarations in the export | `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker --from-export` | Accepted in an initially empty Lean kernel environment, exit 0 |
| `nanoda_bin` | Accepted the same export with the three-axiom allowlist, exit 0 |
| Negative control for nanoda | Empty allowlist rejected at `propext`, exit 1 |

The local export contained 214,190,439 bytes. Its SHA-256 was `b34ee7229568a25e486e05b27e90218e1002986c7065ee4ac0859f354669f025`. This identifies the tested file. Build paths and fresh names may affect serialization. Recreate the export locally using the following Bash commands in a fresh checkout with the complete Linux toolchain. The temporary directory is removed on exit.

```bash
set -euo pipefail
root="$PWD"
sha256sum -c verification/SHA256SUMS --quiet
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd "$root/homotopy-types"
lake exe cache get
lake build Solution
export LEAN_PATH="$work"
cp "$root"/{supplements,dedekind,connection,comparison,singular}/*.lean "$work/"
for unit in Counting Ratio TheoremT ZLogLog TopologyBridge Chains LowDegree \
    Families Estimate Asymptotic CountingResult Stars Nerve Carriers Transport \
    Tuples Simplices Uniform Geometry Compare Invariance TheoremTFinal \
    SingularFrame Integral Quotients Fill Boxes Mesh Universal Subdivision \
    Small Polyhedron HomologyComparison Statement; do
  lake env lean -R "$work" -o "$work/$unit.olean" "$work/$unit.lean"
done
lake env leanexport Statement -- \
  VertexCounting.paper_via_singular VertexCounting.paper_via_vietoris \
  VertexCounting.integral_comparison VertexCounting.comparison \
  VertexCounting.theorem_T VertexCounting.theorem_T_via_singular > "$work/T.export"
sha256sum "$work/T.export"
lake env leanchecker --from-export "$work/T.export"
python3 - "$work" <<'PY'
import json, sys
from pathlib import Path
work = Path(sys.argv[1])
config = dict(use_stdin=False, export_file_path=str((work / "T.export").resolve()),
              permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
              unpermitted_axiom_hard_error=True, num_threads=3,
              nat_extension=True, string_extension=True)
(work / "nanoda.json").write_text(json.dumps(config))
config["permitted_axioms"] = []
(work / "control.json").write_text(json.dumps(config))
PY
lake env nanoda_bin "$work/nanoda.json"
if lake env nanoda_bin "$work/control.json" >"$work/control.log" 2>&1; then
  echo 'The negative control unexpectedly passed' >&2
  exit 1
fi
grep -F 'unpermitted axiom' "$work/control.log"
```

## Line sums, Theorems 1B and 1C

Run `bash verification/magnitudes.sh` separately. [Sources and definitions](../magnitudes/) · [Clean build and axiom reports](https://github.com/taecoshida/lean-proofs/actions/runs/52120621518/job/161164403236).

## Ideal pairs of size eleven

Run `bash verification/obstructions.sh` separately. [Proof outline](../obstructions/) · [Clean build and axiom reports](https://github.com/taecoshida/lean-proofs/actions/runs/52121771309/job/161168069367).

## Prescribed constants

Run `bash verification/prescribed.sh` for the PTE project, large-prime witnesses, obstructions and simultaneous local criterion. [Clean build and axiom check](https://github.com/taecoshida/lean-proofs/actions/runs/52122991936/job/161171982829).

## Sparse rank and the elementary abelian bounds

Run `bash verification/fixed.sh`. [Clean build and axiom check](https://github.com/taecoshida/lean-proofs/actions/runs/52124913671/job/161178117068).

## Nonexistence of the fixed-dimensional limit

Run `bash verification/kalai.sh`. [Clean build and axiom check](https://github.com/taecoshida/lean-proofs/actions/runs/52126359523/job/161182733651).

## Face exchanges

Run `bash verification/layers.sh` to rebuild the homology layers, necessary inequalities, distance bounds and shortest walks to the acyclic endpoint. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52127973254/job/161187866822).

## Extremal torsion

Run `bash verification/extrema.sh` to include the sharp finite binomial estimate, general reduction to a rational tree, lower density and previous fixed-dimension checks. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52128650525/job/161190033950).

## Percolation and vanishing gap

Run `bash verification/pins.sh` to rebuild the zero-gap implication and the earlier palette estimates. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52129194378/job/161191789157).

## Separated roots

Run `bash verification/lifting.sh` to rebuild the general lifting bound and the preceding Prouhet–Tarry–Escott results. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52129794557/job/161193691801).

## The Newman threshold

Run `bash verification/newman.sh` for all four parts of Remark 1.9, including both orders of limits, the low-dimensional obstruction and the counting implication. The script isolates two different modules named Uniform. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52130688123/job/161196581832).

## Removing direct summands

Run `bash verification/removal.sh` for sharp paths with arbitrary preserved and removed summands, vertex estimates and the signed complement identity. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52131602414/job/161199538131).

## A common proper deck on seven vertices

Run `bash verification/seven.sh` to verify the two explicit complexes, all card matches, all integral identities and the conclusion `Many 7 2`. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52132799837/job/161203365939).

## Coloring projections

Run `bash verification/projections.sh` to rebuild the original group theorem and the finite-additive coloring for symmetric idempotents over ℤ[1/6]. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52133311007/job/161205009778).

## Line sums across alphabets

Run `bash verification/alphabet.sh` for the extremal functions, the sparse dimension bound, the presentation and incidence statements, and the binary classification. [Clean build and axiom checks](https://github.com/taecoshida/lean-proofs/actions/runs/52134180738/job/161207805215).
