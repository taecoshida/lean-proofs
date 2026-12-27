# Lean proofs

Lean 4 formalizations of results from preprints by Tae Coshida, most of them prepared for the
[Palomar](https://palomar-registry.org/) registry. The four original folders are standalone Lean projects. Additional files use the pinned projects described below.

## Hexagon

[Original PDFs and TeX for all nine preprints](https://github.com/taecoshida/mathematical-discoveries/tree/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon) · [Rebuild instructions and checks](verification/)

Snapshot of 27 December 2026. The table records specific verified statements. None of these rows certifies that every assertion of the paper is formalized. The new proofs and verification tooling were prepared with AI assistance. The original Palomar project files are unchanged.

| Paper | Lean coverage | Remaining scope |
|---|---|---|
| [07427v3](https://hexagonmath.org/2612.07427v3) · Homotopy types | [Realization](homotopy-types/), [counting](supplements/Counting.lean), [limit](supplements/Ratio.lean), [homotopy quotient](supplements/TheoremT.lean), [singular homology](supplements/TopologyBridge.lean), [double logarithm](supplements/ZLogLog.lean), [Dedekind numbers](dedekind/), [counting results](connection/CountingResult.lean), [open stars](connection/Stars.lean), [integral comparison](comparison/Compare.lean), [unconditional Theorem 1.1](comparison/TheoremTFinal.lean) | The full exchange, uniform asymptotic and other statements of the manuscript are also incomplete. |
| [03617v2](https://hexagonmath.org/2612.03617v2) · Kronecker height | [Both main theorems](kronecker-height/Solution.lean), including the square spectrum | No line-by-line certification of every intermediate result |
| [03780v1](https://hexagonmath.org/2612.03780v1) · Prouhet–Tarry–Escott | [Minima at 2, 3, 5, 7](pte-eleven/Solution.lean). [Witnesses at 11, 13, 17, 19 and splitting for multiples](local-minima/LargePrimeWitnesses.lean) | Exclusion of valuation zero at the last four primes, full divisor and simultaneous criterion |
| [05144v3](https://hexagonmath.org/2612.05144v3) · Line sums | [Selected threshold and growth results](https://github.com/taecoshida/line-sum-palomar/tree/fb7ded25601b8bc5f2be2f593c15c7d9a68a91cf), [1A](companions/line-sum-hia/), [1C critical line and lower bound](critical-support/CriticalSupport.lean) | General two-magnitude construction of 1B, upper support bound of 1C and unverified scope of the original manuscript |
| [08086v1](https://hexagonmath.org/2612.08086v1) · Kochen–Specker | [Main coloring theorem](kochen-specker-s3-6/) | Bruhat–Tits comparison, further remarks and a choice-free proof |
| [08097v1](https://hexagonmath.org/2612.08097v1) · Fixed dimension | [All-dimensional strict numerical gap for d ≥ 6 and pivot constants](supplements/RankGap.lean) | Sparse matrix rank proof, torsion bounds, packing and nonexistence theorem |
| [08098v1](https://hexagonmath.org/2612.08098v1) · Face exchanges | [Profile criterion, layer interlacing and equality on subpaths](supplements/Profiles.lean) | Group and simplicial realization, distance theorem for the constructed complexes |
| [09049v1](https://hexagonmath.org/2612.09049v1) · Pinned source | [Lattice colouring, separation, norm and error estimates](supplements/PinnedSource.lean) | Probability, percolation estimates and uniform spectral gap |
| [09051v1](https://hexagonmath.org/2612.09051v1) · Homology decks | [26 source modules and declaration checks](companions/homology-deck/) | Concrete geometric plans and the unconditional common-deck theorem |

### Theorem T (Theorem 1.1 of 2612.07427v3)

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

The [comparison proof](comparison/) uses ordered tuples of sufficiently close points of the actual realization. The [carrier argument](comparison/Carriers.lean) constructs integral chain maps. Two maps with the same acyclic carrier induce the same homology map by [chain homotopy](comparison/Transport.lean). The [cone formula](comparison/Simplices.lean) uses the incidence signs of the original project. The [metric argument](comparison/Uniform.lean) uses finite support to contract cycles without increasing the allowed scale. The [geometric argument](comparison/Geometry.lean) makes the comparison in both directions using closed simplices and open vertex stars. A [homotopy left inverse](comparison/Invariance.lean) gives an injection on the original homology groups. Applying this in both directions gives equality of cardinalities, including the infinite case.

The earlier route [through singular homology](supplements/TopologyBridge.lean) remains separate. Its premise `Comparison` identifies the signed simplicial group order with Mathlib's singular homology order. The general [nerve theorem](connection/Nerve.lean) would suffice for that premise. Neither premise occurs in `theorem_T`. The [clean rebuild](https://github.com/taecoshida/lean-proofs/actions/runs/52111533762) prints the complete statement and transitive axioms.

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

Licence: MIT, except for [kochen-specker-s3-6](kochen-specker-s3-6/), which has its own licences (Apache 2.0 for the code,
CC BY 4.0 for the documentation).
