# Simultaneous simplicial trees and exact exchange distances

For [2612.08098v1](https://hexagonmath.org/2612.08098v1), run `bash verification/simultaneous.sh` in a fresh checkout. The proof uses [integer presentations](../slots/), [homology layers and distances](../layers/) and the chain definitions from [homotopy-types](../homotopy-types/). All results below hold for every d ≥ 2.

## Results

- [Eventual](Eventual.lean) proves the common intersection criterion for a prescribed finite abelian torsion group T, arbitrary finite abelian target groups and any deficit k, with the vertex count free. The conclusion holds for **every sufficiently large vertex count**, including when k = 0 or target groups repeat. The common homology is ℤᵏ × T. [Intersection](Intersection.lean) proves the actual intersection for at least two targets and the face counts for all subsets.
- [CommonFaces](CommonFaces.lean) proves that when k > 0 all options are distinct, every transversal gives a rational tree and every subset has the specified presentation using the columns of [SlotColumns](SlotColumns.lean). The invariant factors are padded with ones. This proof uses equally long slots.
- [Meet](Meet.lean) takes the gcd of each column of the padded invariant factors. [OptimalFamily](OptimalFamily.lean) proves that the minimum common deficit is the maximum pairwise profile distance. Every greater deficit is possible too, with sufficiently many vertices.
- [OptimalPair](OptimalPair.lean) proves that the least number of single-face replacements between representatives of **any two finite abelian groups** is exactly their profile distance. It realizes an isometric Boolean cube on one vertex set. [BooleanPaths](BooleanPaths.lean) shows equality on every subpath of every shortest walk between the groups.
- [FixedFamily](FixedFamily.lean) proves d+1 ≤ N_d ≤ d+C and the resulting limit for each fixed family. C may depend on the groups. The ratio to the paper's leading term tends to one for fixed groups, taking a nontrivial group of largest order as the reference.

## Construction

[ColumnFaces](ColumnFaces.lean) works for any finite list of integer columns in a positive-rank free module. Start with a basis on edges, then add five triangles for each subtraction. [Difference](Difference.lean) uses three fresh vertices. [Synthesis](Synthesis.lean) assigns a separate output edge to every requested vector, even for repeated columns. The extra d−2 vertices per face are shared across the graph. [Orientation](Orientation.lean) computes all three signs, and [Elimination](Elimination.lean) identifies the actual integral homology. Adding an output cone imposes exactly one column, simultaneously for all subsets.

This alternative proof does not establish the prescribed binomial capacity, the leading vertex estimate uniformly over varying groups, or the fixed-dimension upper bound for general families. For direct summands the separate [uniform estimate](../removal/) still applies.
