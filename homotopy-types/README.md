# Prescribed torsion in the homology of simplicial complexes with few vertices

Lean 4 formalization of the realization theorem, Theorem 1.2 (i) and (ii), of the preprint
[hexagon:2612.07427v2](https://hexagonmath.org/2612.07427v2) by Tae Coshida. The proof follows the
construction of version 2. That construction was found during this formalization; version 1
([hexagon:2612.07427v1](https://hexagonmath.org/2612.07427v1)) used a different and longer one.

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
`ℤ/m₁ ⊕ ⋯ ⊕ ℤ/mᵣ`, in degree `d − 1`. This is Theorem 1.2 (i) and (ii) of version 2, with the
statement on the skeleton. The first theorem above is the case `d = ⌊n/2⌋ + 1` with a slightly smaller
capacity.

Homology is a homotopy invariant, so the number `h(n)` of homotopy types of complexes on `n` vertices
satisfies `log₂ h(n) ≥ C(n − 14, ⌊n/2⌋ − 1)`. This is asymptotically `2⁻¹⁴ · C(n, ⌊n/2⌋)`.
Theorem 1.1 of version 2 has the slightly larger constant `3 · 2⁻¹⁵`. Homotopy invariance and the asymptotics are not formalized.

## Idea of the proof

Let `⊥` be the first vertex, and let `d = ⌊n/2⌋ + 1` in the first three theorems. The complex
contains all sets of at most `d` vertices and all sets of `d + 1` vertices that contain `⊥`, except the cones over a chosen family `R`
of `d`-sets. It also contains a family `E` of `d + 1`-sets that avoid `⊥`. The homology in degree
`d − 1` is then the group with generators `R` and one relation for each member of `E`.

The other vertices are `n − 13` main vertices and 12 auxiliary ones. A list of `k`-sets of main
vertices, in which neighbours differ by one exchange, carries the binary digits of the `mᵢ`. At each
set of the list a few triangles on auxiliary vertices impose `y = 2x − θz` for a digit `θ`, and edges
between neighbouring sets carry `z` and `y` to the next step. Along the digits of `m` the last value
is `m z`, and setting it to zero leaves `ℤ/m`. Eight colours on the list keep the steps from
interfering.

## Not covered

The exchange of single faces (Theorem 1.2 (iv)), the number of `d`-dimensional faces in (iii), homotopy
invariance, the upper bound from Dedekind numbers, Theorem 1.1 as stated, and Theorem 1.5.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | The definitions and the four statements. Imports Mathlib only. |
| `Solution.lean` | The same statements with proofs. |
| `HomotopyTypes/Words.lean` | The list of words, its colours and the separation property. |
| `HomotopyTypes/Layout.lean` | The list as `k`-sets, and its length. |
| `HomotopyTypes/Homology.lean` | Chains, homology, and the presentation by `R` and `E`. |
| `HomotopyTypes/Gadget.lean` | The auxiliary vertices, the local equations and binary digits. |
| `HomotopyTypes/Faces.lean` | Boundaries of the faces in `E`. |
| `HomotopyTypes/Realization.lean` | The homology of the complex. |
| `HomotopyTypes/Main.lean` | The construction on `n` vertices, in degree `⌊n/2⌋`. |
| `HomotopyTypes/General.lean` | The construction in every dimension `d` with `3 ≤ d ≤ n − 13`. |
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
here, wrote this Lean development, and drafted version 2 of the preprint.

Licence: MIT.
