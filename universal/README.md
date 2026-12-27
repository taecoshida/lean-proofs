# A common deck for exponentially many cyclic orders

This directory proves the compact cyclic construction in Hexagon 2612.09051v1. Run `bash verification/universal.sh` in a fresh checkout. The script rebuilds the original 26 [homology-deck modules](../companions/homology-deck/) and this extension in order.

## Unconditional statements

* [CyclicDeck](CyclicDeck.lean) proves `OB.Rim.Short.common_cyclic`. For every k ≥ 4 and every n ≥ 5k+2, one deck of rational 2-trees on n vertices realizes **every cyclic order from 1 to 2^k−1**. All proper induced subcomplexes have torsion-free integral homology. This covers all amounts of padding, including zero.
* `OB.Rim.Short.exponential` proves the bound of 2^⌊(n−2)/5⌋−1 distinct isomorphism classes on one deck for every n ≥ 22. The theorem `unbounded` follows. These proofs construct the witness of `OB.UShort`. They do not assume `UPlan`, `VPlan` or a geometric certificate.

## How the construction is checked

1. [RawColumns](RawColumns.lean) derives nondegeneracy and distinctness of the actual triangles from independence. [CochainCut](CochainCut.lean) checks the cut matrix over the integers by testing cochains in arbitrary abelian groups and applying the test to its own cokernel. The inverse rows give a divisibility test at every vertex. [Retained](Retained.lean) and [SealTest](SealTest.lean) handle all ordinary root triangles.
2. [ShortPositions](ShortPositions.lean), [ShortChords](ShortChords.lean) and [MissingChords](MissingChords.lean) implement the compact list with the d endpoints rotated by three. In this code k counts bridges, so the number of digits is k+1. Extra vertices are inserted on the last zero step. [CycleFaces](CycleFaces.lean) encodes every triangle, including the two bit-dependent root faces and the fixed root face at each readout.
3. [SpokeChain](SpokeChain.lean) proves that the cut equations have only the zero solution and telescopes the rim. [ClosingValue](ClosingValue.lean) computes the closing value and the effects of individual defects. [ShortTest](ShortTest.lean) supplies the probes for the root, private pairs, all rim vertices and all padding.
4. [DigitCounts](DigitCounts.lean) and [CycleSymmetry](CycleSymmetry.lean) check the conditional interchange on actual faces. [CyclicDeck](CyclicDeck.lean) combines it with the support test and the integral homology calculation.

The short construction alone does not cover the two- and three-bit cases below 22 vertices or the simultaneous construction for several cyclic factors.
