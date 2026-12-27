# Prescribed constants at eleven roots

[2612.03780v1](https://hexagonmath.org/2612.03780v1), corollary on the exact simultaneous local criterion. Run `bash verification/prescribed.sh` from the repository root. This rebuild includes the obstruction proofs.

[Simultaneous.lean](Simultaneous.lean) proves `PteEleven.prescribed_constant` for every nonzero integer c. Divisibility by 422378820864000 is equivalent to the existence of a **single set of eleven distinct integers** A such that the monic root polynomial shifted by c has distinct roots over the reals and over the eight indicated p-adic integer rings, and no rational root. The proof of `sufficiency` also imposes splitting at every larger prime dividing c. The variant `repetitions_allowed` drops distinctness of A. The statement concerns local splitting. It does not produce two globally integral sets.

- [Distinct](Distinct.lean), [Scale](Scale.lean) and [Rescale](Rescale.lean) retain distinct Hensel lifts and rescale certificates to cover units and larger valuations.
- [SmallValuations](SmallValuations.lean) and [LargeValuations](LargeValuations.lean) handle small and large primes. [AllPlaces](AllPlaces.lean) combines the conditions by the Chinese remainder theorem and spaces the integer representatives.
- [RealRoots](RealRoots.lean) and [SplitReal](SplitReal.lean) locate the eleven roots in disjoint intervals and exclude rational roots by integrality.

This uses an alternative proof for intermediate valuations. The general separated-root lemma is not a separate dependency.
