# A reduction to ordinary local uniqueness

For [2612.09049v1](https://hexagonmath.org/2612.09049v1), the remaining percolation input is [stated explicitly](LocalUniqueness.lean) as `Links.bernoulli_input`. The Lean proof of `Links.pinned_source` uses that hypothesis. The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument. The zero-gap theorem [requires no such input](../pins/ZeroGap.lean). Run `bash verification/links.sh`.

For the ordinary iid Bernoulli field let H(s) consist of sites whose full open cluster has ℓ¹ diameter at least s. The input S1 at p requires both probabilities below to decay faster than every inverse power of r, uniformly in the center u.

* The cube of sup radius r about u misses H(r).
* Two points of H(r/10) in that cube are disconnected in its concentric double.

These are the estimates invoked from Drewitz, Ráth and Sapozhnikov in the paper. The assertion that they hold throughout the supercritical regime has **not** been proved here. No gap, finite-volume variance estimate, or event for a pinned field appears in S1. The proof of [local_uniqueness_gap](LocalUniqueness.lean) works directly with S1 at a single parameter.

## Proof

1. [LargeComponent](LargeComponent.lean) proves the exit argument for truncating an open cluster. [Selection](Selection.lean) makes a common local choice at each center and scale and shows that failure of a link forces one of three ordinary percolation events. [LinkProbability](LinkProbability.lean) proves measurability of these events and the probability comparison. [PolynomialTail](PolynomialTail.lean) uses only a polynomial estimate of degree d+4 with an explicit multiplier.
2. [RadialIndex](RadialIndex.lean) orders the sites by sup radius with ℓ¹ distance breaking ties. [Clamp](Clamp.lean) clips each coordinate to the interval [−t,t] to get the successive centers. [ShellRead](ShellRead.lean) proves that a link reads only earlier sites, strictly away from the origin, so its law on the finite product agrees with the ordinary lattice law. [FirstFailure](FirstFailure.lean) groups failures by least depth. [TwoEvents](TwoEvents.lean) proves the bound of two possible links per depth. The color penalty in [OrdinaryLink](OrdinaryLink.lean) telescopes to at most one half.
3. [CubeIndex](CubeIndex.lean) bounds the size and overlap of clipped windows by V = (4k+1)^d. [Clipped](Clipped.lean) proves connectivity. The first min(V,n) sites are forced open, where n is the number of free sites. This includes the inner cube. [SourceReach](SourceReach.lean) and [RadialChain](RadialChain.lean) connect the source to a window on success. [OrdinaryGap](OrdinaryGap.lean) constructs all the data needed by the [uniform comparison](../unpin/), with one common V for every radius. The resulting positive lower bound is simultaneous over all one-pin cubes and all finite nonempty pin sets in infinite volume.
