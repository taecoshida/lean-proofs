# From the critical parameter to a single local connection condition

For [2612.09049v1](https://hexagonmath.org/2612.09049v1). Run `bash verification/merger.sh` with the pinned toolchain. All variables here are ordinary iid site variables on the full lattice unless specified.

## Results

* [SiteCoupling](SiteCoupling.lean) constructs the monotone coupling from independent three-valued coordinates. [Supercritical](Supercritical.lean) proves that the critical parameter is in [0,1) for d ≥ 2 and that θ(p) is positive when p is strictly above it.
* [Abundance](Abundance.lean) and [Supercritical](Supercritical.lean) prove **without any percolation estimate** that if θ(p) > 0, the probability that the origin cube of radius r misses all clusters of ℓ¹ diameter at least r tends to zero. [InfiniteArms](InfiniteArms.lean) proves that extinction everywhere is unchanged by modifying finitely many sites. This event is independent of each finite arm test. Intersecting with the decreasing arm events and passing to the limit proves that extinction has probability zero.
* [ScaleFree](ScaleFree.lean) proves a radius-independent version of the [finite box test](../bernoulli/SingleBox.lean). For a single r ≥ 2, failure probability at most 1/T(d) suffices for percolation and the simultaneous uniform gap, where T(d) = 2 · 192^(2d+4) · 577^(2d) · 35^d. [CoarseGrid](CoarseGrid.lean) rounds centers to a grid. [MassStep](MassStep.lean) tracks the probability of *some* failure in a whole neighborhood. A failure at the next scale forces two independent bad neighborhoods among at most 577^d grid locations. Iterating the bound eventually pays the scale-dependent cost of the earlier criterion.
* [Merger](Merger.lean) proves the paper's gap statements from one remaining local hypothesis. If a positive gap fails at a strictly supercritical p < 1, then for **every sufficiently large** r the next event has probability greater than 1/(2T(d)).

## Remaining assertion

For each d ≥ 2 and p strictly between the critical parameter and 1, at arbitrarily large integer r, the following event has probability at most 1/(2T(d)). Two sites in the cube of sup radius 4r about the origin belong to open clusters of ℓ¹ diameter at least ⌈4r/10⌉ but are disconnected inside the concentric cube of radius 8r. Only one center and one constant are needed. No rate or separate cluster existence estimate is required.

The assertion is `Renormalization.merges`. The proof `S1_merges` derives it from [the local uniqueness estimates](../links/LocalUniqueness.lean) used by the paper. **The implication from the supercritical parameter alone to this assertion is open in the formalization.** The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument.
