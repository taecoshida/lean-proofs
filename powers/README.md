# Limits along direct powers

[PowerLimit.lean](PowerLimit.lean) proves part (b) of the packing limits proposition of [2612.08097v1](https://hexagonmath.org/2612.08097v1) for every fixed dimension d ≥ 2 and nontrivial finite abelian group G. Both minima are included. For each minimum, γ is the supremum over r ≥ 1 of r log₂|G| divided by choose(V(Gʳ)−1,d). The theorem proves 0 < γ ≤ μ and convergence of V(Gʳ) / (r log₂|G|)^(1/d) to (d!/γ)^(1/d).

[PowerSeparation.lean](PowerSeparation.lean) proves the corollary. In every dimension d ≥ 6 there exists a single nontrivial finite abelian group whose direct powers give a strictly smaller limit than the powers of ℤ/2 for both minima.

1. [RootCoker](RootCoker.lean) proves that the quotient in root coordinates captures exactly the torsion even for incomplete skeletons. [CostModel](CostModel.lean) relates both minima to finite integer presentations by actual projected simplex boundaries.
2. [MixedBlocks](MixedBlocks.lean), [BlockSums](BlockSums.lean) and [ProductCoker](ProductCoker.lean) allow unequal block sizes. The maps preserve linear independence for trees and give integral quotient isomorphisms, including torsion for general complexes.
3. [GroupPowers](GroupPowers.lean) and [Remainders](Remainders.lean) assemble powers. Using (r−1) divided by u leaves a remainder block of size between 1 and u, so one construction includes exponents divisible by u.
4. [PowerRates](PowerRates.lean), [PowerLower](PowerLower.lean) and [PowerRoom](PowerRoom.lean) prove the bounds with integer rounding. The only packing input is the [verified packing theorem](../nibble/Rodl.lean).

Run `bash verification/powers.sh` from the repository root. The replay includes the [density limit](../assembly/) and all its dependencies.
