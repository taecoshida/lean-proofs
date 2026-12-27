# Separated-root lifting

[2612.03780v1](https://hexagonmath.org/2612.03780v1), the separated-root lemma in Section 5. Run `bash verification/lifting.sh` from the repository root. This includes the previously verified [simultaneous criterion](../prescribed/).

[SeparatedRoots](SeparatedRoots.lean) gives the exact eleven-root conclusion as `PteEleven.Lifting.eleven`, with a nodup multiset in the p-adic integers and the shifted polynomial identity. The underlying `separated_roots` theorem works for any finite indexing type and injective integer family.

For each center, D is the sum of the valuations of its differences from the other centers, and delta is the largest such valuation. When the valuation of c exceeds D + delta at every center, [LocalBall](LocalBall.lean) rescales each factor in the product. [LinearLift](LinearLift.lean) applies Hensel lifting to the resulting polynomial with affine reduction and nonzero slope. Reduction modulo the first power of p distinguishing any two centers then proves disjointness.
