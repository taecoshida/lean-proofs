# Two whole groups on a single proper homology deck

[SevenResult.lean](SevenResult.lean) proves `SevenDeck.explicit_pair`,
`SevenDeck.realizes` and `SevenDeck.two_orders` without a layout hypothesis.
Both complexes have seven vertices, all edges and fifteen triangles.
Their first integral homology groups have orders one and two. Both are rational
2-trees. Every proper induced subcomplex has torsion-free first homology.

[SevenData](SevenData.lean) lists the triangles and integer matrices.
[MatrixCertificate](MatrixCertificate.lean) reduces the boundary computation
to a change of basis and one updated column. [CheckedMatrices](CheckedMatrices.lean)
verifies the identities against the actual triangles, including a support test
which implies torsion-freeness on all proper subsets. [SubsetPermutation](SubsetPermutation.lean)
gives a bijection on all 128 subsets preserving size and the number of contained
triangles. It restricts to the 126 nonempty proper subsets. The original
[deck argument](../companions/homology-deck/Deck.lean) identifies the integral
homology of paired cards. Finite certificates are checked using Lean's kernel.
Search and matrix inversion software are not required for verification.

This is a separate concrete example for the question of 2612.09051v1.
The common-deck claims for arbitrary lists and exponential families require
further work. No claim of minimality is made. Run `bash verification/seven.sh`.
