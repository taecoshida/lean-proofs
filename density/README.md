# Lifting the uniform inequality to higher densities

Hexagon [2612.09049v1](https://hexagonmath.org/2612.09049v1). Rebuild with `bash verification/density.sh`.

## Unconditional comparisons

[UniformLift](UniformLift.lean) proves `Density.box_lift`. For 0 < p ≤ u < 1 any nonnegative constant valid on an individual one-pin cube at p also works on the same cube at u. A common constant over all radii at p therefore works **simultaneously** at every higher density below one, for all radii and all finite nonempty pin sets in infinite volume. This last assertion uses [gap_bound](../transfer/InfiniteTransfer.lean). It does not compare two infinite-volume gaps directly. The theorem `zero_subcritical` gives zero gap below the critical density. The [zero-θ implication](../pins/ZeroGap.lean) also applies at criticality whenever θ vanishes there.

For the finite comparison take independent Bernoulli fields X and Y of parameters p and q satisfying 1−u = (1−p)(1−q). Put Z = X ∨ Y and freeze Y. [FiniteMean](FiniteMean.lean) and [Overlay](Overlay.lean) give the product calculation. [VarianceLift](VarianceLift.lean) bounds the average conditional variance from below by p/u times the variance at u, by induction on the number of sites. [LegalSite](LegalSite.lean) uses the actual path test, with the tested site closed. [EnergyLift](EnergyLift.lean) bounds the average conditional energy from above by p/u times the energy at u. The two factors cancel.

## A sufficient local uniqueness estimate

[IntervalEstimate](IntervalEstimate.lean) shows that failure at a strictly supercritical u < 1 would force the same fixed positive lower bound on the probability of local separation throughout every closed supercritical interval ending at u, for **all sufficiently large radii uniformly**. Thus the density may vary with the radius in the remaining test. One successful [finite test](../merger/) at any smaller positive density also suffices.

[OrdinaryEstimate](OrdinaryEstimate.lean) spells out the growth bound (1.6) and the second probability inequality of (1.7) in [Drewitz, Ráth and Sapozhnikov, §1 and §2.1](https://arxiv.org/pdf/1212.2885). The event uses the ordinary site law, full clusters, ℓ¹ diameter and the doubled sup-norm cube. It proves the conversion from the real threshold R/10 to the integer cutoff and from the displayed exponential estimate to the [merger condition](../merger/Merger.lean).

[DensityConclusion](DensityConclusion.lean) gives three implications. The estimate at the parameter of interest suffices. Estimates at all rational supercritical parameters suffice. Even a sequence approaching the critical point from above with the weaker merger condition suffices. These estimates are hypotheses of that approach. The [full gap theorem](../shore/PinnedGap.lean) now follows from a separate site exploration argument. A successful axiom check verifies a formal implication and does not supply its hypothesis.
