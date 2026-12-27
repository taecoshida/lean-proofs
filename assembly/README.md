# The packing limit for maximum torsion

[PackedDensity.lean](PackedDensity.lean) proves part (a) of the packing limits proposition in [2612.08097v1](https://hexagonmath.org/2612.08097v1). For each d ≥ 1 the maximum base-two logarithm of the torsion order, divided by choose(n−1,d), tends to the supremum of the same ratio over n ≥ d+1. The theorem includes both bounds on the supremum.

The [finite maximum](../extrema/MaximumTree.lean) is attained by a rational tree. [CopyRows](CopyRows.lean) and [CopyEntries](CopyEntries.lean) embed the nonroot vertices of each copy in increasing order and preserve the integral incidence signs. [BlockMinor](BlockMinor.lean) puts the copies on the diagonal and fills uncovered rows with root columns. The determinant is the exact power of the original determinant. The [packing theorem](../nibble/Rodl.lean) supplies enough copies at every sufficiently large size.

Run `bash verification/assembly.sh` from the repository root. Part (b) concerns group isomorphism and the two vertex minima, which are separate from the determinant calculation.
