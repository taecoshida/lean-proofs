# Nonexistence of a universal limit

[2612.08097v1](https://hexagonmath.org/2612.08097v1). [NoLimit.lean](NoLimit.lean) proves the main theorem for all d ≥ 6 and for each of the two minima. Run `bash verification/kalai.sh` at the repository root. It includes the earlier [sparse rank and elementary abelian results](../fixed/).

## Statement

`GroupSample` ranges over finite nontrivial additive commutative groups. The filter `byOrder` takes the order of the group to infinity. The numerator of `normalized` is the ordinary vertex minimum when q is false, and the minimum on rationally acyclic full-skeleton complexes when q is true. The denominator is the d-th root of the base-two logarithm of the group order.

- `Kalai.separation` proves that the lower limit is strictly smaller than the upper limit.
- `Kalai.no_limit` rules out any real limit.
- The hypothesis is just d ≥ 6. In particular, the construction, enumeration bound, analytic estimates and matrix rank theorem are proved in the repository.

## Proof

[MinorSum](MinorSum.lean) proves a rectangular Cauchy–Binet identity summing over all ordered samples. Repeated columns contribute zero. Each unordered basis occurs R! times. [Laplacian](Laplacian.lean), [Coordinates](Coordinates.lean), [GramIdentity](GramIdentity.lean) and [TwoRoots](TwoRoots.lean) give the Gram determinant in [KalaiDet](KalaiDet.lean). This uses a direct signed cancellation on the full simplex and the two eigenvalues 1 and n. The resulting ordered sum of squared minors is R! times n raised to the power B.

[MaximalMinor](MaximalMinor.lean) identifies the integral homology group with the quotient lattice of the selected columns. [MinorTree](MinorTree.lean) proves rational acyclicity for each nonzero minor. [LargeTree](LargeTree.lean) constructs the high-torsion tree by averaging. Counting all ordered samples gives a finite estimate with denominator F^R/R! in place of the sharper binomial coefficient in the paper. [LogDensity](LogDensity.lean) and [LargeGroups](LargeGroups.lean) retain the required asymptotic constant. [Fast](Fast.lean) combines the estimates with the strict numerical gap.

The packing proposition, the sharp finite sandwich and the general maximum-over-trees reduction are separate results. No packing theorem is used in this proof.
