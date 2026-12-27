# Face exchange for direct summands

For every nontrivial finite abelian group A, an isomorphism A ≃ G × H and d ≥ 2,
[direct_summand](DirectSummand.lean) constructs a shortest walk from A to H.
Every vertex of the walk is a simplicial rational tree with full lower skeleton.
Distance is the maximum absolute difference of the prime-power layer widths.
Both top-face differences attain this value, as does the length. Every subpath is sharp.
The endpoint H can be trivial, and the removed summand can also be trivial.

[PrimeSlots](PrimeSlots.lean) and [CommonPrime](CommonPrime.lean) organize the
prime-power factors of G into cyclic slots with a common prime. The [vertex
budget](ReindexTree.lean) uses the combined digit count. [PairMinimum](PairMinimum.lean)
defines the minimum for pairs with optimal overlap, proves it is attained, and gives
finite bounds and a uniform ratio tending to one with d. The leading term is
α(d,A) d, using the initial group A. [TransposeSign](TransposeSign.lean) proves
the signed complement transpose identity separately.

These results cover direct summands in 2612.08098v1. Arbitrary pairs, simultaneous
families and the full fixed-size capacity theorem remain outside this folder.
Run `bash verification/removal.sh` from the repository root.
