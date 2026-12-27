# Four whole groups on one proper homology deck

[EightResult.lean](EightResult.lean) proves `EightDeck.explicit_family`,
`EightDeck.realizes` and `EightDeck.four_orders` (the statement `OB.Many 8 4`).
Four rational 2-trees on eight vertices have complete 1-skeletons, 21 triangles
apiece and the same size-graded deck of proper induced integral homology groups.
Their whole first homology groups are cyclic of orders 1, 2, 3 and 4, respectively.
Every proper induced subcomplex has torsion-free first homology.

* [EightData](EightData.lean) gives the four triangle lists and integer matrices.
* [EightMatrix](EightMatrix.lean) and [EightChecks](EightChecks.lean) certify a
  unimodular basis change and a single column update for each oriented boundary
  matrix. For orders greater than one, the triangles with unit update coefficient
  cover every vertex. This gives the proper-subset torsion test.
* [EightCards](EightCards.lean) matches each example with the first by a
  permutation of all 256 subsets preserving cardinality and triangle count.
  Restriction to the 254 nonempty proper subsets and composition give every
  pairwise comparison. The [deck theorem](../companions/homology-deck/Deck.lean)
  derives the integral homology of paired cards. The matching is unlabelled.

Run `bash verification/eight.sh` from the repository root. The finite certificates
are checked in the Lean kernel without calling search or matrix inversion software.
This example addresses a finite case of 2612.09051v1. We make no minimality claim.
The geometric construction for arbitrary lists and the general growth bounds
remain open in this formalization.
