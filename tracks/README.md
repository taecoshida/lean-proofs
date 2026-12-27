# Separated tracks with a variable number of columns

For [2612.08098v1](https://hexagonmath.org/2612.08098v1), the uniform capacity lemma is proved by [UniformTrack.lean](UniformTrack.lean). The number of columns w can be any integer at least eight. The bound is choose(n−2,d) / (10000 w⁴ 4ʷ) for n ≥ 32 w² + 4 and 2 ≤ d ≤ n−4, with q = min(d,n−d−2).

* [FlexibleLines](FlexibleLines.lean) and [FlexibleTrack](FlexibleTrack.lean) generalize the twelve-column construction in the homotopy types project. A column is an index in Fin w. The columns of the eight colors are specified by an injection. Vertices consist of the root, the main set and one disjoint pool for each column. During a move the separation test works with any pair of common columns. During a block change only the specified color can be shared.
* [Avoidance](Avoidance.lean) and [SpaceEstimates](SpaceEstimates.lean) prove both binomial estimates using integer arithmetic. [TrackInputs](TrackInputs.lean) includes the prime choice, the single-block alternative and the q = 2 base case.
* [ProgramSpace](ProgramSpace.lean) sets w = m+20 and uses the exact positive constant from the paper. If the real budget B ≥ 1 satisfies the size condition, there is space for at least 100(m+1) B positions.

Run `bash verification/tracks.sh`. The capacity lemma supplies the positions. Realizing the simultaneous presentations on these positions with the required number of operations is a separate step. The [eventual realization theorem](../simultaneous/) uses a different construction.
