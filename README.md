# Lean proofs

Lean 4 formalizations of results from preprints by Tae Coshida, most of them prepared for the
[Palomar](https://palomar-registry.org/) registry. The four original folders are standalone Lean projects. Additional files use the pinned projects described below.

## Hexagon

[Research Timeline](https://github.com/taecoshida/mathematical-discoveries/blob/main/RESEARCH_TIMELINE.md) · [Preprints and TeX sources](https://github.com/taecoshida/mathematical-discoveries#hexagon) · [Reproduction instructions](verification/)

Each link in the middle column opens a fixed snapshot. The scope column identifies selected results. For Knudsen–Weinberger, the [declaration map](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/coverage.tsv) lives alongside the manuscript. Mathematical arguments outside the listed statements require separate review.

<!-- papers:start -->

| Hexagon | Lean entry point | Selected scope |
|---|---|---|
| [2612.07427v4](https://hexagonmath.org/2612.07427v4) | [Homotopy types of simplicial complexes](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/singular/Statement.lean) | Two proofs of Theorem 1.1 using singular homology and Vietoris comparison |
| [2612.09681v1](https://hexagonmath.org/2612.09681v1) | [Regularization and the Knudsen–Weinberger conjecture](https://github.com/taecoshida/knudsen-weinberger/blob/ae4328d10df43da376f1bd7a3606b97d65c523e7/lean/CLAIMS.md) | Six formal statements. The correspondence with the literature and the examples are argued in the paper. |
| [2612.08097v2](https://hexagonmath.org/2612.08097v2) | [Torsion realization in fixed dimension](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/powers/PowerLimit.lean) | Direct-power limits. The lower-envelope deduction is in the paper. |
| [2612.08098v2](https://hexagonmath.org/2612.08098v2) | [Simultaneous realization and face exchanges](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/schedule/CompleteFamily.lean) | Joint realizations, profile criterion and distance with the stated size assumptions |
| [2612.09051v2](https://hexagonmath.org/2612.09051v2) | [Common homology decks](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/multi/CommonFamily.lean) | Finite-family construction with a common deck of proper induced subcomplexes |
| [2612.09049v2](https://hexagonmath.org/2612.09049v2) | [Poincaré inequality for a pinned source](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/shore/PinnedGap.lean) | Uniform gap in the strictly supercritical regime and vanishing when the percolation probability is zero |
| [2612.08086v2](https://hexagonmath.org/2612.08086v2) | [Kochen–Specker coloring of rational directions](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/descent/AnotherColoring.lean) | Second coloring construction by lattice descent for the specified directions |
| [2612.05144v4](https://hexagonmath.org/2612.05144v4) | [Line sums and sharp imbalance thresholds](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/alphabet/AllThresholds.lean) | Fixed-alphabet threshold theorem. See the coverage notes for the separate realization results. |
| [2612.03780v2](https://hexagonmath.org/2612.03780v2) | [Local minima for the size-eleven Prouhet–Tarry–Escott problem](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/prescribed/Simultaneous.lean) | Prescribed constant and simultaneous local splitting. Global ideal solutions remain outside the claim. |
| [2612.03617v2](https://hexagonmath.org/2612.03617v2) | [Integer kernel heights under Kronecker products](https://github.com/taecoshida/lean-proofs/blob/8d1852c504878a0e2e5295384e2ead429bdfee87/kronecker-height/Solution.lean) | Extremal heights and square spectrum |
| [2612.09971v1](https://hexagonmath.org/2612.09971v1) | [Counting homotopy types by allowing interference](https://github.com/taecoshida/lean-proofs/blob/33fcba21a496a016e4835db60b280cd57bfa3af1/allowing-interference/Build.lean) | Two-rate construction and cyclic homology, explicit lower bound for n ≥ 46, logarithmic order and double logarithm |

<!-- papers:end -->

### Earlier editions and detailed verification notes

[Original PDFs and TeX for the nine-paper archive of 27 December](https://github.com/taecoshida/mathematical-discoveries/tree/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon) · [Rebuild instructions and checks](verification/)

Snapshot of 28 December 2026. The table records specific verified statements. None of these rows certifies that every assertion of the paper is formalized. The new proofs and verification tooling were prepared with AI assistance. The original Palomar project files are unchanged.

| Paper | Lean coverage | Remaining scope |
|---|---|---|
| [07427v3](https://hexagonmath.org/2612.07427v3) · Homotopy types | [Realization](homotopy-types/), [counting](supplements/Counting.lean), [limit](supplements/Ratio.lean), [homotopy quotient](supplements/TheoremT.lean), [singular homology](supplements/TopologyBridge.lean), [double logarithm](supplements/ZLogLog.lean), [Dedekind numbers](dedekind/), [counting results](connection/CountingResult.lean), [open stars](connection/Stars.lean), [Vietoris comparison](comparison/Compare.lean), [integral simplicial–singular comparison](singular/), [unconditional Theorem 1.1](singular/Statement.lean), [Theorems 1.2–1.3 and 1.7, Lemma 1.5, Corollaries 1.4, 1.6 and 1.8](exchange/), [Remark 1.9(a)–(d) and the certified crossover](newman/) | No line-by-line coverage of every intermediate argument |
| [03617v2](https://hexagonmath.org/2612.03617v2) · Kronecker height | [Both main theorems](kronecker-height/Solution.lean), including the square spectrum | No line-by-line certification of every intermediate result |
| [03780v1](https://hexagonmath.org/2612.03780v1) · Prouhet–Tarry–Escott | [Minima at 2, 3, 5, 7](pte-eleven/Solution.lean). [Witnesses at 11, 13, 17, 19 and splitting for multiples](local-minima/LargePrimeWitnesses.lean). [All eight exact minima and full divisor](obstructions/), [simultaneous local criterion](prescribed/), [separated-root lifting lemma](lifting/) | Main results and separate lifting bound covered. Intermediate arguments use some alternative proofs |
| [05144v3](https://hexagonmath.org/2612.05144v3) · Line sums | [Selected threshold and growth results](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf), [1A](companions/line-sum-hia/), [1B and 1C including the attained minimum](magnitudes/), [critical line](critical-support/CriticalSupport.lean), [Theorems 1 and 9 over every alphabet, Corollary 11](alphabet/), [Lemma 8 in the stated dimension with all magnitudes, and the short lower bound](direct/) | No line-by-line coverage of every intermediate argument |
| [08086v1](https://hexagonmath.org/2612.08086v1) · Kochen–Specker | [Main coloring theorem](kochen-specker-s3-6/), [coloring symmetric idempotents over ℤ[1/6], Remark 8.7](projections/), [primitive directions, all three parts of Lemma 3.1, the pair rule, graph distance and the root obstruction](directions/), [the Γ-equivariant comparison with the subdivided Bruhat–Tits tree over ℚ₃](bruhat/), [rational quaternion lifts and the projective action of SO₃(ℚ)](hamilton/), [a second proof of the coloring theorem using lattice descent with a dependency check](descent/), [first suitable coloring and gluing without choice, applied to the actual coset tree](enumerate/) | The recursion is choice-free. The concrete Mathlib setup and the definition of the original projective theorem still use classical choice |
| [08097v1](https://hexagonmath.org/2612.08097v1) · Fixed dimension | [All-dimensional strict numerical gap for d ≥ 6 and pivot constants](supplements/RankGap.lean), [sparse rank theorem, torsion identities and elementary abelian bounds](fixed/), [ordered Kalai formula, large torsion and nonexistence of both limits](kalai/), [sharp finite sandwich, tree reduction and lower density](extrema/), [fractional matching and Rödl’s asymptotic packing theorem](nibble/), [the packing limit for maximum torsion, Proposition (a)](assembly/), [both direct-power limits, Proposition (b), and their separation for d ≥ 6](powers/) | Main results and packing consequences covered. Some arguments use alternative proofs |
| [08098v1](https://hexagonmath.org/2612.08098v1) · Face exchanges | [Profile criterion, layer interlacing and equality on subpaths](supplements/Profiles.lean), [group layers, necessity, geodesics and the acyclic endpoint](layers/), [direct summands, vertex bounds and signed transpose](removal/), [simultaneous integral presentations from the group profiles](slots/), [simultaneous trees for every sufficiently large vertex set, exact minima for arbitrary families and pairs, and the fixed-family vertex limit](simultaneous/), [uniform capacity lemma and explicit space for the bounded-register program](tracks/), [unconditional general lower bounds, both vertex asymptotics for families obtained by deleting cyclic factors at optimal deficit, and conditional fixed-size results](familycost/), [explicit vertex count for all choices, fixed-size optimum and cube above it, and the uniform limit for sublinear log orders](program/), [signed inverse sampling, simultaneous homology and complementary transfer](panel/), [realization of register programs by actual faces on separated tracks](wire/), [the prescribed binomial capacity, optimal paths, and both uniform and fixed-dimension vertex estimates](schedule/), [simultaneous kernel, cokernel, face count and all other reduced degrees](kernel/) | C1 including the full subset refinement and C2–C3 proved in the integral simplicial chain model |
| [09049v1](https://hexagonmath.org/2612.09049v1) · Pinned source | [Lattice colouring, separation, norm and error estimates](supplements/PinnedSource.lean), [zero gap when θ(p) = 0](pins/), [ordered comparison on finite products, forcing, and a positive gap on each finite cube](ordered/), [lossless transfer of any common box bound to all nonempty finite pin sets, and a cylinder support estimate](transfer/), [removing extra pins and a uniform positive gap from local connection tests](unpin/), [explicit radial connection tests, local selection and reduction of the supercritical theorem to S1](links/), [uniform positive gap at high density and a one-box criterion for any parameter](bernoulli/), [supercritical abundance and a radius-independent one-event criterion](merger/), [lifting a cube bound to every higher density and reduction to one cited estimate](density/), [two-arm bound and a finite increasing connection criterion](seeds/), [full gap theorem](shore/PinnedGap.lean) | Both implications proved under the paper’s stated assumptions. An alternative argument allows a wider path region |
| [09051v1](https://hexagonmath.org/2612.09051v1) · Homology decks | [26 source modules and declaration checks](companions/homology-deck/), [two distinct whole groups on one seven-vertex deck](seven/), [four distinct cyclic groups on one eight-vertex deck](eight/), [a nine-vertex single exchange preserving the deck and group order, labelled recovery and the fixed-order consequence](nine/), [compact cyclic construction for every n ≥ 5k+2 with k ≥ 4 and the exponential bound for all n ≥ 22](universal/), [cyclic construction for every k ≥ 2 and n ≥ 6k+2](long/), [common deck for arbitrary finite families, simultaneous bound 1+5s+9B, and fixed-order applications](multi/) | All three main theorems proved in the integral simplicial chain model. The two list arrangements in the paper are replaced by the hub construction |

### Face exchanges, homology decks and the pinned source

The [face exchange construction](schedule/CompleteFamily.lean) and [common deck construction](multi/CommonFamily.lean) now prove the main results of 08098 and 09051 without the former geometric assumptions. For 09049, [Shore.pinned_gap](shore/PinnedGap.lean) gives a uniform positive gap above the ordinary site threshold and a zero gap when θ(p) = 0. The [proof guide](shore/) explains how finite site exploration, volume growth and a two-arm bound replace a local uniqueness hypothesis. [Rebuild and independent proof checks](verification/README.md#full-pinned-source-theorem).

### Exchange and uniform vertex bounds

[The new proofs](exchange/) give independent swaps for arbitrary subsets of the cyclic factors, the torsion bound for general complexes and the uniform vertex asymptotic for both minima. [The verification run](https://github.com/taecoshida/lean-proofs/actions/runs/52118748383) rebuilt the 19 extension files and checked 23 axiom reports.

### Theorem T (Theorem 1.1 of 2612.07427v3)

**Reproduce Theorem 1.1.** At [CI commit 6a3a3fd](https://github.com/taecoshida/lean-proofs/tree/6a3a3fd51ff6d858e1929b5fcf0b797beefd15aa), run `bash verification/counting.sh topology`. On the default branch, run `bash verification/replay.sh topology`. See the [checkout instructions](verification/README.md#theorem-11-at-the-ci-commit) for the two proof checks.

**Theorem 1.1 is proved unconditionally.** The [paper statement](singular/Statement.lean) is checked by two paths, one using [integer singular homology](singular/HomologyComparison.lean) and one using [fine ordered tuples](comparison/TheoremTFinal.lean). Both count geometric homotopy types. The original `Comparison` premise is now a proved theorem.

For every n ≥ 27, the complete interval of positive group orders through 2 raised to the version 3 capacity is realized. The capacity divided by the central binomial coefficient tends to 3/32768. Both statements are unconditional. The topology is the subspace topology on barycentric coordinates. The count h is the number of classes of the resulting spaces under continuous homotopy equivalence. The injection from complexes to their facet antichains gives h ≤ M, with M the Dedekind number.

The [antichain argument](dedekind/) proves the classical Kleitman estimate for M. The following [counting statements](connection/CountingResult.lean) are now checked.

| Declaration | What is proved | Additional input |
|---|---|---|
| `dedekind_limit` | log₂ M divided by the central binomial coefficient tends to 1 | None |
| `upper_limsup` | The corresponding limsup for h is at most 1 | None |
| `orders_theta`, `orders_double_log` | Matching order and double-log estimate for the number of **distinct homology orders** | None |
| [`vietoris_comparison`](comparison/Compare.lean) | Linear equivalence of the integral simplicial and sufficiently fine ordered tuple homology groups | None beyond the stated scale and empty face conditions |
| [`order_invariant`](comparison/TheoremTFinal.lean) | Invariance of the order of the original reduced homology group under continuous homotopy equivalence | None |
| [`theorem_T`](comparison/TheoremTFinal.lean) | Finite lower bound, liminf and limsup inequalities, logarithmic order and double logarithm for **homotopy types** | None |
| [`integral_comparison`](singular/HomologyComparison.lean) | Integer linear equivalence with Mathlib singular homology for a positive number of vertices in every positive degree | None |
| [`comparison`](singular/HomologyComparison.lean) | Original `Comparison` premise from TopologyBridge | None |
| [`theorem_T_via_singular`](singular/HomologyComparison.lean) | The original conditional counting theorem with its premise proved | None |
| [`paper_via_singular`, `paper_via_vietoris`](singular/Statement.lean) | All four conclusions with explicit logarithms, binomial coefficients and real subtraction | None |

The [Vietoris proof](comparison/) uses ordered tuples of sufficiently close points of the actual realization. The [carrier argument](comparison/Carriers.lean) constructs integral chain maps. Two maps with the same acyclic carrier induce the same homology map by [chain homotopy](comparison/Transport.lean). The [cone formula](comparison/Simplices.lean) uses the incidence signs of the original project. The [metric argument](comparison/Uniform.lean) uses finite support to contract cycles without increasing the allowed scale. The [geometric argument](comparison/Geometry.lean) makes the comparison in both directions using closed simplices and open vertex stars. A [homotopy left inverse](comparison/Invariance.lean) gives an injection on the original homology groups. Applying this in both directions gives equality of cardinalities, including the infinite case.

The [singular proof](singular/) constructs the comparison with Mathlib's actual integer singular homology using chains subordinate to the open stars. It applies to every positive degree. The more general `NerveComparison` in [Nerve.lean](connection/Nerve.lean) is a separate sufficient statement and is not required here. The [Vietoris rebuild](https://github.com/taecoshida/lean-proofs/actions/runs/52111533762) and [combined rebuild](https://github.com/taecoshida/lean-proofs/actions/runs/52113851928) print the statements and their transitive axiom reports.

The original [project notes](homotopy-types/README.md) describe that project in isolation. The formalization above concerns version 3.

## Original standalone projects

| Folder | Result | Preprint |
| --- | --- | --- |
| [kronecker-height](kronecker-height/) | Exact extremal heights of integer kernels under Kronecker products | [hexagon:2612.03617](https://hexagonmath.org/abs/2612.03617) |
| [pte-eleven](pte-eleven/) | Local minima of the size-eleven ideal Prouhet–Tarry–Escott constant at 2, 3, 5 and 7 | [hexagon:2612.03780](https://hexagonmath.org/abs/2612.03780) |
| [homotopy-types](homotopy-types/) | Prescribed torsion in the homology of simplicial complexes with few vertices | [hexagon:2612.07427v3](https://hexagonmath.org/2612.07427v3) |
| [kochen-specker-s3-6](kochen-specker-s3-6/) | Kochen–Specker colorability of the rational directions of norm 2ᵃ3ᵇ | [hexagon:2612.08086v1](https://hexagonmath.org/2612.08086v1) |

The preprints and the formalizations have not been peer reviewed by a human. AI systems did most of
the work; each project's README and, where present, `formalization.yaml` give the details.

The line-sum formalization is in [line-sum-palomar](https://github.com/taecoshida/line-sum-palomar).

Licence: MIT, except for [kochen-specker-s3-6](kochen-specker-s3-6/) and [directions](directions/), which share their own licences (Apache 2.0 for the code,
CC BY 4.0 for the documentation).
