# The sharp finite sandwich for torsion

[2612.08097v1](https://hexagonmath.org/2612.08097v1), Lemma 2.1(c) and the sandwich and lower density lemma. Run `bash verification/extrema.sh` from the repository root. It also replays the [fixed dimension rank bounds](../fixed/) and [Kalai enumeration and nonexistence result](../kalai/).

For d ≥ 1 and n ≥ d+1 set R = choose(n−1,d), B = choose(n−2,d), F = choose(n,d+1). Let m be the greatest order of the torsion subgroup of integral homology in degree d−1 on n vertices. The maximum in [MaximumTree](MaximumTree.lean) ranges over all face sets. A rational d-tree with full skeleton and exactly n vertices attains it. Thus it is also the maximum for the complexes in the manuscript.

- [Completion](Completion.lean) and [Reduction](Reduction.lean) extend an independent column system and inject the underlying set of torsion classes into the middle homology of a rational tree. The injection uses representatives and is only used to compare cardinalities.
- [SharpAverage](SharpAverage.lean) counts injective samples and all orderings of a single nonzero minor. Together with the ordered sum of squares this gives both sharp sides of the finite inequality.
- [Sandwich](Sandwich.lean) proves n^B ≤ choose(F,R) m², m² ≤ n^B and m² ≤ (d+1)^R, followed by the corresponding base-two logarithmic bounds.
- [DensityLimit](DensityLimit.lean) proves the lower limit of log₂(m)/R is at least log₂((d+1)/e)/2.

The packing proposition and its consequences for direct powers are outside this proof.
