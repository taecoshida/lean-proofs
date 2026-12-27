# The threshold in Remark 1.9

[2612.07427v3](https://hexagonmath.org/2612.07427v3). Run `bash verification/newman.sh` at the repository root. The counting proof uses a separate search path because its comparison library and the realization library have different modules named Uniform.

[Reading](Reading.lean) writes the proposed inequality using the natural logarithm, while x is the d-th root of the base-two logarithm of the group order. The exact change-of-base factor is included. The value false of q chooses the ordinary minimum, true the rational-tree minimum.

[LogWindow](LogWindow.lean) proves 0.5307 < 1/(e ln 2) < 0.5308 by rational estimates. [Crossover](Crossover.lean) proves strict monotonicity, locates the unique crossing, and certifies 3.2838 < x* < 3.2839. All decimal bounds are exact rational inequalities.

| Remark | Lean declarations | Conclusion |
|---|---|---|
| (a) | [below, fixed_failure, varying_failure](UniformReading.lean), [floor_bound, simple_failure](VertexFloor.lean) | For any vanishing error sequence the proposed upper bound eventually fails below a fixed cutoff strictly less than x*. This includes any fixed nontrivial group and every varying family with limiting x below x*. The elementary vertex floor already suffices below e ln 2. |
| (b) | [allowance_limit, at_or_above, above](UniformReading.lean) | An explicit uniform vanishing error works for x ≥ x*. Above any fixed larger cutoff it can be omitted for all sufficiently large d. |
| (c) | [iterated, strict_improvement](Iterated.lean), [upperLimit_lower, small_failure](SmallDimensions.lean) | Taking the upper limit over group order first and then sending d to infinity gives 1/e. This is strictly below the proposed coefficient. In dimensions 2 through 5 the upper limit strictly exceeds that coefficient. |
| (d) | [log_consequence](LogConsequence.lean) | The quotient of the iterated base-two logarithm of h(n) by n tends to one, via the unconditional singular homology proof. |

The statements concern the mathematical interpretations in the preprint. They make no claim about the intended wording of other authors.
