# A finite increasing connection test

This gives a second route to the supercritical direction of [2612.09049v1](https://hexagonmath.org/2612.09049v1). Run `bash verification/seeds.sh` for the clean build. The two-arm estimate is unconditional. [The full result](../shore/) uses the two-arm estimate from this directory with a more flexible path radius.

## Statement

Fix d ≥ 2 and densities 0 < p < u < 1. Take integers 1 ≤ r and 0 ≤ s ≤ r. Put M = (2s+1)^d and K = 2 · 7^d · [cut d](../merger/ScaleFree.lean). Write B(x,s) for the sup-norm cube.

[spanAt](SeedSpan.lean) is a single increasing event. For every nonzero vector e with coordinates in {−1,0,1}, there is an open path from B(0,s) to B(8r e,s) inside B(0,16r). The paths can start at different vertices and can belong to different clusters. The [finite probability](FiniteCrossing.lean) is taken on B(0,16r) without pins.

[Seeds.finite_span](SeedCriterion.lean) proves a simultaneous uniform positive gap at u if

* r · (u−p) · p^M ≥ K · 3^d · M, and
* the chance at p that the event fails is at most 1/K.

A single successful test suffices. In particular the same conclusion holds if, for one fixed s, the event has the required probability at arbitrarily large r. The [full paper implication](FiniteCrossing.lean) takes the existence of certificates for every strictly supercritical u as a hypothesis. The proof in [Wide](../shore/Wide.lean) allows a larger fixed multiple of r in place of 16r. [ConnectionScale](../shore/ConnectionScale.lean) verifies this version. No uniqueness or percolation assumption enters the proof of the finite test itself.

## Why the starting points can differ

[Seeds.two_arms](IntervalArms.lean) holds for any d and any density interval as above. At **some** q strictly between p and u, the probability of the following event is at most 3^d · M / (r · (u−p) · p^M). Two vertices of B(0,s) have open paths to the exterior of B(0,4r) but are disconnected inside B(0,4r). The choice of q can depend on r. This is a fixed-seed estimate. The bound deteriorates when s grows.

1. [Derivative](Derivative.lean) proves a finite-product differentiation formula and a mean value bound. [Bulk](Bulk.lean) bounds the expected drop of a decreasing statistic under opening an entire seed by the sum of its site influences divided by the probability of opening the seed.
2. [BoundaryLabels](BoundaryLabels.lean) counts the classes of boundary sites under open connectivity in the observation cube, keeping a closed boundary site as a singleton. Opening sites can only lower the count. [SeedArms](SeedArms.lean) and [SeedDrop](SeedDrop.lean) show that a failure at a seed forces a strict drop upon opening it.
3. [SeedLaw](SeedLaw.lean) uses translation invariance and the restriction of the lattice law to finitely many sites. [Surface](Surface.lean) selects a thin boundary between radii 2r and 3r and bounds the overlap of translated seeds by M. The surface-to-volume ratio gives the factor 1/r.
4. At q the increasing connection event is at least as likely as at p. Outside both failure events one can choose a representative in each seed and connect representatives in adjacent seeds. [SeedMesh](SeedMesh.lean) implements this choice locally. [SeedCriterion](SeedCriterion.lean) applies the earlier block iteration and [lifts](../density/UniformLift.lean) the bound from q to u.
