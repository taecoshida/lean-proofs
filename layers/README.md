# Homological obstructions and shortest exchanges

[2612.08098v1](https://hexagonmath.org/2612.08098v1). Run `bash verification/layers.sh` from the repository root. This checks the integral chain definitions, the independent switches in [exchange](../exchange/), the numerical profile lemmas and this directory.

## From complexes to the distance

- [PowerLayers](PowerLayers.lean) takes the dimension of the quotient of p^a G by p^(a+1) G over the prime field. Index a starts at zero. [FiniteSupport](FiniteSupport.lean) proves monotonicity and finite support for finite groups. [ProfileDistance](ProfileDistance.lean) proves that the supremum of absolute layer differences is attained.
- [ModExact](ModExact.lean) and [WidthLoss](WidthLoss.lean) prove a loss of at most k dimensions from quotienting by a k-generated subgroup. The proof restricts an integer presentation of the kernel to the preimage of a power subgroup.
- [AddedFaces](AddedFaces.lean) constructs the surjection of homology groups when adding top faces and identifies the image generating the kernel. [Necessity](Necessity.lean) gives both inequalities for extensions with a prescribed common part. The pair and family lower bounds apply to complexes with a full skeleton.
- [Geodesics](Geodesics.lean) bounds the group distance along a walk and proves equality on every subpath if equality holds at the endpoints.

## Realization with one acyclic endpoint

[Cube](Cube.lean) and [TreeCube](TreeCube.lean) exhibit the Hamming distances of an actual family of trees with independent switches. [CyclicEndpoint](CyclicEndpoint.lean) and [OptimalRemoval](OptimalRemoval.lean) give the following unconditional result. Fix d ≥ 2 and r cyclic factors of orders ≥ 2 with a common prime divisor. There is a vertex set and a walk of r exchanges through rational trees from a realization of the product to one with trivial middle homology. No shorter walk is possible, even among complexes with a full skeleton. The layer distance on every subpath equals its length.

General simultaneous sufficiency for prescribed groups, shortest realizations for arbitrary pairs and the uniform vertex budget in the manuscript remain separate questions for this formalization.
