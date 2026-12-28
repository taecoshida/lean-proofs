# From one pinned cube to a finite set of sources

This extension for [2612.09049v1](https://hexagonmath.org/2612.09049v1) connects the [finite product calculation](../ordered/) directly to the [infinite product variational gap](../pins/). Run `bash verification/transfer.sh` from the repository root using the [pinned environment](../verification/).

- [BoxLaw](BoxLaw.lean) computes the law of an arbitrary finite injective sample from the infinite Bernoulli field.
- [ShiftPaths](ShiftPaths.lean) translates a box to any chosen pin. Opening additional pins preserves each legal update at a free site.
- [Restriction](Restriction.lean) pulls a function of the pinned field back to the box. Variance is preserved. The extra pinned coordinates have zero conditional variance.
- [EnergyBound](EnergyBound.lean) reduces the infinite energy sum to the sampled coordinates and compares each term by integration.
- [InfiniteTransfer](InfiniteTransfer.lean) proves the covering condition and applies the comparison.

For any cylinder function and any enclosing cube of radius at least one centered at a pin, `BoxTransfer.support_bound` gives the variance inequality with constant p^m/m, where m is the number of noncentral sites. This bound depends on the support. For 0 < p < 1 and positive dimension, `BoxTransfer.gap_bound` transfers **any common lower bound** on the one-pin box gaps along arbitrarily large radii to the infinite lattice, for every nonempty finite set of pins. The set need not be connected. No loss in the constant occurs.

The hypothesis of `positive_of_boxes` is explicit. The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument. The bound p^m/m alone tends to zero as the radius grows.
