# Rebuilding the Hexagon proofs

The working snapshot uses Lean 4.37.1. Use a fresh checkout with Git, Bash, Python 3, elan and standard Linux tools available. Install the toolchain with `elan toolchain install leanprover/lean4:v4.37.1`. The first run fetches the pinned Mathlib dependencies and their build caches. Project proof files are built from source. Run the commands from the repository root.

```sh
bash verification/replay.sh topology
bash verification/replay.sh all
```

The first command includes Theorem 1.1 and the new standalone profile, gap and lattice lemmas. The second command runs all suites. Each suite can also be selected individually. [The manual workflow](../.github/workflows/hexagon-suite.yml) uses fresh standard Linux runners.

| Suite | Proof input | Checks |
|---|---|---|
| topology | [homotopy-types](../homotopy-types/) and [supplements](../supplements/), [Dedekind bound](../dedekind/), [counting](../connection/), [integral comparison and Theorem 1.1](../comparison/) | Build Solution, then compile the extra declarations and query their axioms |
| kronecker | [kronecker-height](../kronecker-height/) | Both main statements |
| pte | [pte-eleven](../pte-eleven/) and [local-minima](../local-minima/) | Minima, integer divisibility and additional witnesses |
| ks | [kochen-specker-s3-6](../kochen-specker-s3-6/) | R2 checks and the two versions of the main statement |
| line-sum | [pinned line-sum project](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf) plus [critical support](../critical-support/) | LRSolution and the critical support bound |
| hia | [line-sum-hia](../companions/line-sum-hia/) | Least dimension and auxiliary checks |
| original | [pinned original archive](https://github.com/taecoshida/mathematical-discoveries/tree/550708b0664a3758145c89a4d990b0cf3b3c3c8b/results/2026-12-21-line-sum-universality/lean) | Verify source hashes, build 161 modules, run the original audit |
| deck | [homology-deck](../companions/homology-deck/) | Rebuild 26 files in dependency order, including Verify.lean |

The [eight-suite run](https://github.com/taecoshida/lean-proofs/actions/runs/52106074551) used the first version of the replay script. The [extended topology rerun](https://github.com/taecoshida/lean-proofs/actions/runs/52107373497) also checks the Dedekind estimate and its application. The [open-star run](https://github.com/taecoshida/lean-proofs/actions/runs/52108460531) adds the geometry of intersections and their acyclicity.

The [unconditional Theorem T run](https://github.com/taecoshida/lean-proofs/actions/runs/52111533762/job/161135452124) rebuilt the realization, counting, comparison and final theorem from source. Its verification branch uses the name `verification/counting.sh` for this version of the replay script. The final declaration is `VertexCounting.theorem_T`.

The [recorded checks](checks.json) list the selected declarations and their transitive axiom reports from the successful project builds. A hypothesis quantified in a theorem statement does not appear in `#print axioms`. The separate conditional reductions use `Comparison` or `NerveComparison`. The final Theorem 1.1 does not use either input. For the deck project inspect `VPlan` and `UPlan`. The [scope table](../README.md#hexagon) identifies open work. Challenge files are separate statement templates. The checks use the proof implementations.

The original manuscripts are preserved in the [versioned archive](https://github.com/taecoshida/mathematical-discoveries/tree/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon). Source and PDF integrity are tested separately there.
