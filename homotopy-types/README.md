# Prescribed torsion in the homology of simplicial complexes with few vertices

Lean 4 formalization of realization theorems of the preprint
[hexagon:2612.07427v3](https://hexagonmath.org/2612.07427v3) by Tae Coshida: Theorem 1.2 (i) and (ii),
the same parts of Theorem 1.3 (for `d ≥ 3` with a slightly smaller capacity), and Corollary 1.6 for
fixed `d`. The
proof of Theorem 1.2 follows the construction of version 2
([hexagon:2612.07427v2](https://hexagonmath.org/2612.07427v2)). That construction was found during this
formalization; version 1 ([hexagon:2612.07427v1](https://hexagonmath.org/2612.07427v1)) used a different
and longer one.

## Results

**`SimplicialRealization.realization`.** Let `n ≥ 27` and let `m₁, …, mᵣ ≥ 2` be integers with

    ∑ ⌈log₂ mᵢ⌉ ≤ C(n − 14, ⌊n/2⌋ − 1).

Then there is a simplicial complex on `n` vertices that contains every set of at most `⌊n/2⌋ + 1`
vertices and whose only nonzero reduced integral homology group is `ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ`, in degree
`⌊n/2⌋`.

**`SimplicialRealization.realization_of_source`.** The same conclusion under the hypotheses of
version 1 of the preprint: `n ≥ 103`, and at most `C(n − 74, ⌊n/2⌋ − 23)` binary digits in total.

**`SimplicialRealization.many_homology_groups`.** Complexes on `n ≥ 27` vertices have at least
`2 ^ C(n − 14, ⌊n/2⌋ − 1)` different finite homology groups in degree `⌊n/2⌋`.

**`SimplicialRealization.realization_all_dimensions`.** Let `d ≥ 3` and `n ≥ d + 13`, and let
`m₁, …, mᵣ ≥ 2` be integers with

    ∑ ⌈log₂ mᵢ⌉ ≤ C(n − 14, d − 2) + C(n − 15, d − 3) − 2.

Then there is a simplicial complex on `n` vertices that contains every set of at most `d` vertices and
no set of more than `d + 1` vertices, and whose only nonzero reduced integral homology group is
`ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ`, in degree `d − 1`. This is Theorem 1.2 (i) and (ii) of versions 2 and 3, with the
statement on the skeleton. The first theorem above is the case `d = ⌊n/2⌋ + 1` with a slightly smaller
capacity.

**`SimplicialRealization.realization_many_blocks`.** Let `d ≥ 3` and `s ≥ d`, let `p ≥ 13` be a prime,
and let `K = C(s − 1, d − 2) + C(s − 2, d − 3) − 3 ≥ 1`. If `∑ ⌈log₂ mᵢ⌉ ≤ K (p − 1)²`, the conclusion
of the previous theorem holds on `n = s + 12 p + 1` vertices. For fixed `d` this capacity has the order
`n ^ d`. **`SimplicialRealization.realization_dimension_two`** is the case `d = 2`, with the capacity
`(p − 1)²` for every `s ≥ 0`.

**`SimplicialRealization.finite_abelian_groups_fixed_dimension`.** For every `d ≥ 2` there is a constant
`C` such that every nontrivial finite abelian group `G` is the only nonzero reduced homology group, in
degree `d − 1`, of a complex on at most `C (log |G|) ^ (1 / d)` vertices that contains every set of at
most `d` vertices and no set of more than `d + 1` vertices.

The last three theorems belong to version 3 of the preprint. There the
capacity for `d ≥ 3` has the number `2` in place of the number `3`. The last
one answers Question 2 of A. Newman, *Small simplicial complexes with prescribed torsion in homology*
([arXiv:1707.09271v2](https://arxiv.org/abs/1707.09271v2)). An unsigned manuscript in
[this repository](https://github.com/TianYiYunYi/Newman-Question-2-Minimum-Vertices-for-Prescribed-Homology),
public since 16 December 2026, answered the question before, by a different construction.

Homology is a homotopy invariant, so the number `h(n)` of homotopy types of complexes on `n` vertices
satisfies `log₂ h(n) ≥ C(n − 14, ⌊n/2⌋ − 1)`. This is asymptotically `2⁻¹⁴ · C(n, ⌊n/2⌋)`.
Theorem 1.1 of versions 2 and 3 has the slightly larger constant `3 · 2⁻¹⁵`. Homotopy invariance and the asymptotics are not formalized.

## Idea of the proof

Let `⊥` be the first vertex, and let `d = ⌊n/2⌋ + 1` in the first three theorems. The complex
contains all sets of at most `d` vertices and all sets of `d + 1` vertices that contain `⊥`, except the cones over a chosen family `R`
of `d`-sets. It also contains a family `E` of `d + 1`-sets that avoid `⊥`. The homology in degree
`d − 1` is then the group with generators `R` and one relation for each member of `E`.

In the first four theorems the other vertices are `n − 13` main vertices and 12 auxiliary ones. A list of `k`-sets of main
vertices, in which neighbours differ by one exchange, carries the binary digits of the `mᵢ`. At each
set of the list a few triangles on auxiliary vertices impose `y = 2x − θz` for a digit `θ`, and edges
between neighbouring sets carry `z` and `y` to the next step. Along the digits of `m` the last value
is `m z`, and setting it to zero leaves `ℤ/m`. Eight colours on the list keep the steps from
interfering.

In the last three theorems there are `12 p` auxiliary vertices: twelve columns over the field with `p`
elements. A block is a line, read at twelve abscissas, so two blocks share at most one vertex and do not
interfere. The list of sets is run through once for each of `(p − 1)²` blocks, alternately forwards and
backwards. Consecutive blocks share a vertex, and two triangles carry `z` and `y` from one to the next.

## Not covered

The exchange of single faces (Theorems 1.2 (iv) and 1.3 (iv)), the number of `d`-dimensional faces in (iii), homotopy
invariance, the upper bound from Dedekind numbers, Theorem 1.1 as stated, and all asymptotic statements on the least
number of vertices as `d → ∞`, in particular Theorem 1.7 and Corollary 1.8 of version 3.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | The definitions and the seven statements. Imports Mathlib only. |
| `Solution.lean` | The same statements with proofs. |
| `HomotopyTypes/Words.lean` | The list of words, its colours and the separation property. |
| `HomotopyTypes/Layout.lean` | The list as `k`-sets, and its length. |
| `HomotopyTypes/Homology.lean` | Chains, homology, and the presentation by `R` and `E`. |
| `HomotopyTypes/Gadget.lean` | The auxiliary vertices, the local equations and binary digits. |
| `HomotopyTypes/Faces.lean` | Boundaries of the faces in `E`. |
| `HomotopyTypes/Realization.lean` | The homology of the complex. |
| `HomotopyTypes/Main.lean` | The construction on `n` vertices, in degree `⌊n/2⌋`. |
| `HomotopyTypes/General.lean` | The construction in every dimension `d` with `3 ≤ d ≤ n − 13`. |
| `HomotopyTypes/Blocks/Faces.lean` | `Faces.lean` for any set of auxiliary vertices. |
| `HomotopyTypes/Blocks/Realization.lean` | The homology of the complex of a track of sets and blocks. |
| `HomotopyTypes/Blocks/Lines.lean` | The blocks as lines, and their order. |
| `HomotopyTypes/Blocks/Track.lean` | The track that runs through the list once for each block. |
| `HomotopyTypes/Blocks/Main.lean` | The realization theorems with many blocks. |
| `HomotopyTypes/Blocks/FixedDimension.lean` | All finite abelian groups in fixed dimension. |
| `CHANGELOG.md` | The changes between published versions, and what is verified. |

## Check

```sh
lake exe cache get
lake build
lake comparator
```

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Status and attribution

The source is an unrefereed preprint. Neither it nor this formalization has been peer reviewed by a
human. Novelty is not established and no priority is claimed. Tae Coshida directed the project and is
responsible for it; no complete human verification of the proof is claimed. AI systems (Anthropic
Claude, OpenAI GPT, Google Gemini) contributed to the preprint. Claude found the construction used
here, wrote this Lean development, and drafted versions 2 and 3 of the preprint.

Licence: MIT.
