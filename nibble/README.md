# Asymptotic packings

[Rodl.lean](Rodl.lean) proves the form of Rödl's packing theorem used in the proof of the packing limits in [2612.08097v1](https://hexagonmath.org/2612.08097v1). For fixed d ≤ k and ε > 0, all sufficiently large m admit a collection of k-subsets of Fin m whose pairwise intersections have size less than d and whose combined number of d-subsets is at least (1 − ε) choose(m,d).

The proof uses a weighted variant of random selection. [Rounding.lean](Rounding.lean) gives a more general intermediate result. For b ≥ 1 and ε > 0, some positive threshold works for every finite b-uniform hypergraph. If nonnegative edge weights give each vertex load at most one and each pair of distinct vertices load at most the threshold, a disjoint collection of positive-weight edges has size at least the total weight minus ε times the number of vertices.

* Independent marks have absence probability exp(−t times the weight). Each vertex receives a private additional mark of weight equal to its deficit.
* Keep isolated marked edges. Remove the vertices hit by any mark. The first and second moments bound the load error after rescaling surviving weights.
* Trim overloaded vertices and charge the expected loss to the sum of the excess loads. Choose a single outcome by averaging the number of selected edges plus the discounted remaining weight.
* Iterate with a threshold independent of the vertex and edge types. For the set system, use reciprocal degree weights and exact binomial counts.

This argument does not require an assumed concentration or packing theorem. The application to homology is separate. Run `bash verification/nibble.sh` from the repository root to replay the proof and check its axiom reports.
