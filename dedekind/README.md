# The Dedekind estimate in the counting proof

This is a direct proof of the classical first-order estimate used in [Theorem 1.1](https://hexagonmath.org/2612.07427v3). The notation M counts all antichains, including the empty family. B is the middle binomial coefficient. There is no assumption about the growth of M in the final application.

1. [Chains](Chains.lean) counts permutations whose initial segments contain a prescribed set. Every proper set is hit by at least n! / B permutations. For a strict pair of nested proper sets, swapping a moving index and a fixed index gives three injections. Together they bound n times the number of joint hits by twice the sum of the individual hit counts.
2. [Low degree](LowDegree.lean) uses comparability in the Boolean lattice. A chain that hits only one member of the family contributes to only one such member. For the other chains, charge pairs of comparable members using the joint-hit bound. If each set is comparable with at most D other members and all sets are proper, then (n − 4D) times the family size is at most nB.
3. [Families](Families.lean) branches on a set with many neighbours. Excluding it deletes one candidate. Including it deletes the candidate and its whole comparable neighbourhood. The two exponential bounds add to at most their parent's bound when δ³(D+1)² ≥ 4.
4. [Estimate](Estimate.lean) uses D = ⌊a n⌋ and δ = a / √n for any fixed 0 < a ≤ 1/8. It separates off the full set and uses the middle layer for the lower bound. For large n the resulting bounds are B ≤ log₂ M ≤ 1 + (1 + 14a) B.
5. [Asymptotic](Asymptotic.lean) lets a approach zero. [CountingResult](../connection/CountingResult.lean) supplies the elementary binomial estimate from [ZLogLog](../supplements/ZLogLog.lean) and applies the result to the actual homotopy quotient. The lower bound for the quotient still needs a comparison between the two homology models.

From the repository root, run `bash verification/replay.sh topology` to verify the dependency chain.
