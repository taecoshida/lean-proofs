# One triangle exchange preserves the deck and the whole group order

[NineDeck.fixed_order_exchange](NineResult.lean) is an unconditional example for
[2612.09051v1](https://hexagonmath.org/2612.09051v1). Two rational 2-trees on
vertices 0 through 8 have all edges and 27 common triangles. Complete one with
{2, 3, 8} and the other with {1, 3, 8}. Their whole first integral homology groups
are respectively ℤ/4 and ℤ/2 × ℤ/2. Both have order four. The second is killed by
two, which distinguishes the groups. Their unlabelled proper integral homology
decks are equal and every proper induced subcomplex has torsion-free homology.
The example makes no claim of minimality.

## Verification

Run `bash verification/nine.sh`. The certificate requires Lean and the pinned
mathlib project. The search and matrix inversion used to find the data play no
role in the replay.

* [NineData](NineData.lean) lists the triangles, unimodular matrices and
  column updates. [Replacement](Replacement.lean) checks the common faces,
  the single exchange, and the distinction between the groups.
* [NineMatrix](NineMatrix.lean) and [NineChecks](NineChecks.lean) verify
  the boundary computations. The first matrix reduces to a single update
  of gain four. [TwoColumns](TwoColumns.lean) handles two independent
  updates of gain two. At every vertex the two coefficient patterns (0,1)
  and (1,1) occur on incident faces. Subtracting their divisibility tests
  recovers both input coordinates. This proves the proper-card condition.
* [NineCards](NineCards.lean) matches all 512 subsets by size and triangle
  count. The [deck theorem](../companions/homology-deck/Deck.lean)
  yields equal integral homology on the 510 nonempty proper cards.
* [Labels](Labels.lean) proves that the ranks on labelled triples recover
  the triangles of any such pair on more than three vertices. In this
  example a labelled triple necessarily distinguishes the complexes.

## The general fixed-order consequence

[OrderTypes](OrderTypes.lean) proves that the groups ℤ/(p^(a−j)) × (ℤ/p)^j
for 0 ≤ j < a have order p^a and pairwise different exponents for every
integer p > 1. `OB.OrderTypes.same_order` derives the common-deck consequence
**assuming** the finite-list assertion of Theorem 1. The arbitrary-list
construction and general growth bounds remain to be formalized. The concrete
nine-vertex result uses none of these assumptions.
