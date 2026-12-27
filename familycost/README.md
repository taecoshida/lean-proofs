# Quantitative bounds for families of groups

For [2612.08098v1](https://hexagonmath.org/2612.08098v1), run `bash verification/familycost.sh`. The minimum is taken over simultaneous rational trees with the optimal number of common top faces. The index type I is finite with at least two elements. The reference group is nontrivial. Logarithms of group orders are in base two.

## Unconditional results

- [CostFloor](CostFloor.lean) bounds every profile coordinate by the logarithm of the group order. It bounds the diameter by the largest such logarithm L. For every family and dimension d ≥ 2 the ratio of the minimum vertex count to the leading term in Corollary C3 is at least d^(-1/d). The fixed-dimension lower bound is d L^(1/d) / (e d^(1/d)). Both estimates allow varying groups.
- [VaryingSlots](VaryingSlots.lean) counts the lost common top faces for any subfamily of a Boolean cube. The loss is exactly the number of coordinates that vary.
- [ProductFamilies](ProductFamilies.lean) proves both parts of C3 for families obtained from one member by deleting cyclic factors, when the number of varying factors is at most the profile diameter. Necessity forces equality. This hypothesis concerns only the finite groups and their decompositions. It holds in particular for diameter zero. The explicit upper ratio is 1 + 420/√d and the fixed-dimension bound is 421 d L^(1/d). The uniform threshold in this case is independent of the family size as well as of the groups.

## Conditional results for arbitrary families

[TrackReduction](TrackReduction.lean) states the outstanding geometric construction as `SingleSlot.Quantitative.OnTracks I`. Given actual separated positions and the operation budget, it must construct the faces, their common homology, the prescribed targets, and all rational transversal trees. **That input is not proved here.** The stronger simultaneous description of the homology for every subset of options also requires a separate construction.

Assuming that one geometric input, the [proved capacity lemma](../tracks/) gives the prescribed-size criterion, including the common group T, and the fixed-size minimum deficit. [FixedPair](FixedPair.lean) gives the fixed-size optimal path and isometric cube. [Inflate](Inflate.lean) proves the numerical estimate for every positive capacity constant. [CostReduction](CostReduction.lean) then gives the fixed-dimension upper bound and uniform limit for arbitrary varying groups. Both statements are conditional on the geometric input. The [free-vertex results](../simultaneous/) are unconditional.
