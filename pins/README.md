# The zero-gap implication for the pinned source

[2612.09049v1](https://hexagonmath.org/2612.09049v1), last assertion of the theorem. Run `bash verification/pins.sh` at the repository root.

[ZeroGap](ZeroGap.lean) proves `PinnedSource.zero_gap` for every d ≥ 1, any finite set of pins and 0 < p < 1. If the probability of an infinite ordinary open cluster at the origin is zero, the infinite-volume variational gap is zero.

- [Percolation](Percolation.lean) defines independent Bernoulli sites by an infinite product measure, nearest-neighbor walks and the ordinary percolation probability. Translation invariance and a countable intersection give finite clusters at all sites almost surely.
- [Permission](Permission.lean) overrides the pins and closes the tested site. All permitted updates lie in the neighborhood of the union of the pins and the ordinary clusters of their neighbors. This is finite almost surely.
- [Vanishing](Vanishing.lean) proves measurability of the path tests and applies dominated convergence as the site leaves every finite set.
- [Variational](Variational.lean) defines the gap via the infimum of energy divided by variance over real cylinder functions of positive variance. The sum for the energy has finite support. The trial function is the unnormalized indicator at one free site. Its variance cancels the identical factor in the energy.

This proof does not require a critical nonpercolation theorem. The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument.
