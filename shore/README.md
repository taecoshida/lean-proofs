# The pinned-source gap for every strictly supercritical density

[Shore.pinned_gap](PinnedGap.lean) proves the theorem of [Hexagon 2612.09049v1](https://hexagonmath.org/2612.09049v1). [Shore.uniform_bound](PinnedGap.lean) expands the finite inequality and infinite-volume quotient. Both statements quantify over all dimensions d ≥ 2. The probabilistic input is proved in Lean.

## What is quantified

* For 0 < p < 1 with p above the ordinary site threshold, a single a(d,p) > 0 works for every radius r ≥ 1 on the cube pinned at the origin, and for every nonempty finite pin set on the infinite lattice.
* For 0 < p < 1 with θ(p) = 0, the infinite-volume gap vanishes for every such pin set. This uses [zero_gap](../pins/ZeroGap.lean).
* The statement leaves the case p = p_c with θ(p) > 0 undecided.

See [onBox](../transfer/InfiniteTransfer.lean) for the enumeration of the free sites and the inequality for every real function on their Boolean cube, [gap](../pins/Variational.lean) for the infimum over positive-variance cylinder functions, and [critical](../links/LocalUniqueness.lean) for the real infimum defining the threshold.

## Proof route

The preprint uses a local uniqueness estimate. Here an alternative proof proceeds through a finite connection event with a dimension- and density-dependent allowance for the width of paths. This avoids assuming local uniqueness, a crossing estimate or a critical nonpercolation result. The fixed-width test in [Seeds](../seeds/) remains a separate sufficient criterion.

The mathematical strategy for obtaining volume growth and using it to make connections draws on S. Diskin, P. Easo, R. Ramanan Radhakrishnan, B. Sudakov and V. Tassion, [Supercritical sharpness of percolation](https://arxiv.org/abs/2603.03257). Their setting is bond percolation. The construction below works with independent sites. In particular a closed endpoint reached from two sides does not join two open paths. The proof is AI-assisted.

1. [Window](Window.lean) identifies the finite product law with the restriction of the infinite site process. [Reseed](Reseed.lean) proves a resampling identity for a random explored region determined by the bits in that region. [Escape](Escape.lean) uses translation counting to find a path avoiding a small forbidden set.
2. [Midpoint](Midpoint.lean) finds a connected seed disjoint from used sites. It has high probabilities of reaching both sides. [Senders](Senders.lean), [Advance](Advance.lean) and [Repeat](Repeat.lean) track auxiliary bits at the sending sites and allow further trials after a success or failure. [Contact](Contact.lean) bounds the probability of many distinct exterior contacts. [Layers](Layers.lean) dominates the auxiliary openings by independent site layers, one per direction.
3. [Moment](Moment.lean) gives a lower exponential moment for the exposed sites. [Trapped](Trapped.lean) bounds the same weighted event from above when the region is trapped. [SurfaceTail](SurfaceTail.lean) combines these at a density strictly below the target. For a seed set S, exploration includes its first closed boundary. The probability that this exploration stays inside a finite box while reaching at least (Ln)^d sites is at most exp(−c n^(d−1)), with sufficient room around that box.
4. [Rim](Rim.lean), [Growth](Growth.lean) and [Many](Many.lean) turn this estimate into volume growth inside a linearly enlarged cube. [OpenMass](OpenMass.lean) counts open vertices only and packs products of the resulting sets over all directions. [Array](Array.lean) uses positive association of decreasing events to select a common pair of indices. [Corridor](Corridor.lean) translates the resulting paths back to a common origin.
5. [Wide](Wide.lean) generalizes the earlier block argument from path radius 16r to (16+8k)r and pays for the enlarged grid. The [two-arm bound](../seeds/IntervalArms.lean) supplies an intermediate density. [ConnectionScale](ConnectionScale.lean) proves the required connections and composes the bounds with [density lifting](../density/) and the earlier transfer to infinite volume.

## Rebuild

From the repository root run `bash verification/shore.sh` with Lean 4.37.1, elan and Bash. It compiles 115 project modules in a temporary directory against the pinned Mathlib environment. The script treats warnings as errors and checks the transitive axiom reports against the allowlist of `propext`, `Classical.choice` and `Quot.sound`. The theorem statements themselves are in [PinnedGap.lean](PinnedGap.lean).
