# A one-box test for the pinned-source spectral gap

This extends the [radial comparison](../links/) for Hexagon 2612.09049v1. Run `bash verification/bernoulli.sh` from the repository root.

For d ≥ 2 and 0 < p < 1 the following declarations use the ordinary Bernoulli site law on the lattice, the box inequalities and the infinite-volume gap of the existing project.

* [dense_gap](BlockGap.lean) proves a simultaneous positive gap for all one-source cubes and all finite nonempty pin sets when K(d) · 3^d · (1−p) ≤ 1. Here K(d) is the explicit positive constant `cost d` in [BlockDecay](BlockDecay.lean). This interval is very narrow. The constants were chosen to simplify the proof.
* [single_box](SingleBox.lean) proves both positive percolation probability and the same uniform gap if **one** integer r ≥ 2 passes a finite test. At the origin require a cluster of ℓ¹ diameter at least r meeting the radius-r cube, and require that all points in the radius-4r cube in clusters of diameter at least ⌈4r/10⌉ connect inside the radius-8r cube. The probability of failure must be at most 1/(K(d) · (16r)^(2d+4)). The definition uses a finite product measure on the radius-16r cube. [OriginTest](OriginTest.lean) proves locality and translation invariance. The theorem `test_law` verifies equality with the lattice probability.
* `S1_passes` proves that the two tails from the paper imply this finite test. The remaining input for `pinned_single_box` is that each p strictly between the critical probability and 1 passes at some radius. The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument. The zero-gap assertion when θ(p) = 0 is unconditional.

## Proof of the finite criterion

[BlockStep](BlockStep.lean) constructs the unit-scale rule and lattice paths. [BlockBypass](BlockBypass.lean) proves that one island of bad centers can be bypassed while keeping one safe coordinate. [BlockTower](BlockTower.lean) iterates this construction by a factor of 64. At consecutive scales a good neighborhood makes the two choices coincide, yielding the links needed for the variance comparison. [BlockProbability](BlockProbability.lean) proves independence of events on disjoint cubes from the product law. A failure at the next scale requires two separated failures. [BlockDecay](BlockDecay.lean) bounds their probability and propagates the quantitative test. [BlockGap](BlockGap.lean) sums the resulting link errors and applies the radial comparison. No asymptotic tail estimate is used by the one-box theorem.
