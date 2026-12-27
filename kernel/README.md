# The simultaneous homology formula in all degrees

Theorem `SingleSlot.Degrees.all_subsets` in [AllSubsets](AllSubsets.lean) is the positive-deficit refinement of Theorem C1 of [2612.08098v1](https://hexagonmath.org/2612.08098v1). Its hypotheses are the prescribed vertex and binomial bounds and the profile inequalities. One common complex, face injection and array of orders work for *every* subset S. The conclusion includes the decompositions of all groups, the intersection, all transversal trees, simpliciality, the face count, both integral homology isomorphisms and vanishing in all remaining degrees. Degree j in the Lean chain convention has j vertices and corresponds to reduced degree j−1.

* [FaceRanks](FaceRanks.lean) computes the rank of the top chains and identifies top homology with the cycles.
* [TwoDegrees](TwoDegrees.lean) computes the Euler relation over the integers. The full skeleton has cycle rank equal to the top face count of a transversal tree.
* [ColumnKernel](ColumnKernel.lean) defines the homomorphism A_S by integral linear combination of exactly the permanent columns and the chosen optional columns. The [cokernel computation](../schedule/AllTracks.lean) and the face count identify the ranks of the two top kernels. Both are free over the integers. This gives an abstract group isomorphism, with no claim of a natural choice across S.
* [AllSubsets](AllSubsets.lean) compares the other chain groups to one transversal and assembles the result. For zero deficit and for C2 and C3 see [CompleteFamily](../schedule/CompleteFamily.lean).

Run `bash verification/kernel.sh` to rebuild the dependency chain and check the axiom reports.
