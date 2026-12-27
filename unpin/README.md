# From local connections to a uniform pinned gap

For [2612.09049v1](https://hexagonmath.org/2612.09049v1), run `bash verification/unpin.sh`.

* [Prefix](Prefix.lean) and [PrefixCost](PrefixCost.lean) prove the additional-pin inequality. For an ordering in which each new site touches the source or an earlier site, let h force the first k coordinates of f to be open. If the variance of h is at most C times its energy with the same restriction on permissions, the variance of f is at most 2(k+C)p⁻ᵏ times its original energy.
* [OpenSet](OpenSet.lean), [WalkCost](WalkCost.lean), [BillBound](BillBound.lean) and [CompareRules](CompareRules.lean) compare any two families of binary update rules independent of the tested bit. At a successful site, a region of at most V sites can be opened legally, and each site belongs to at most V regions. Charging all possible subsets of a region gives the explicit factor F = 4^(V+1) 2^V V / p^V. This proof uses a larger constant than the paper. The factor is independent of the volume.
* [Entrance](Entrance.lean) and [ConnectedMoves](ConnectedMoves.lean) prove the required legal access for a connected region meeting the actual restored open cluster. The first entrance argument closes the site under test.
* [LocalTests](LocalTests.lean) specifies the finite events, their support, their failure probabilities and their connection to the source. The color penalty must be at most one half. [ProjectionLaw](ProjectionLaw.lean) integrates out the auxiliary variable. [GapTests](GapTests.lean) proves that one V ≥ 1 for these tests on all boxes with more than V free sites gives a common lower bound p^V / (2(V + 4F)) on all one-pin cubes and on the infinite variational gap for every finite nonempty pin set. For the latter conclusion, arbitrarily large boxes suffice.

The existence of these tests in the supercritical regime is an explicit hypothesis. The result on [zero gap](../pins/) when the infinite-cluster probability vanishes is unconditional.
