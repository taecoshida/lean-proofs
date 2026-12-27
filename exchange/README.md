# Realization, exchanges and vertex bounds

These files extend the [original construction](../homotopy-types/) for [2612.07427v3](https://hexagonmath.org/2612.07427v3). The source of the preprint is [here](https://github.com/taecoshida/mathematical-discoveries/blob/d41465a411821a388967da50e4f039fb5c3ae4da/hexagon/2612.07427v3/paper.tex). The [counting result](../singular/Statement.lean) is Theorem 1.1. This directory treats the other numbered theorems, lemma and corollaries in Section 1. Proofs may follow different routes from the manuscript. The numerical discussion in Remark 1.9 and line-by-line certification of intermediate lemmas are separate questions.

Run `bash verification/extra.sh` from the repository root. It builds Solution, compiles the extension in dependency order with warnings as errors and checks the axiom reports. A single run checks all entries below.

| Paper | Lean statement | Scope |
|---|---|---|
| 1.2, 1.3 | [realization_v3, blocks_v3](RealizationV3.lean) | Both capacities, independent exchanges for every subset, including the empty list and the two-dimensional block case |
| 1.4 | [central_groups](Groups.lean) | Arbitrary finite abelian groups throughout the middle range |
| 1.5 | [torsion_square, torsion_upper](Torsion.lean) | Finiteness and the real power bound using an integral lattice and Gram determinant |
| 1.6 | [absolute_upper](Uniform.lean) | One absolute constant, 421 |
| 1.7 | [two_sided, uniform_cost](Uniform.lean) | Simultaneous relative error for both minima, with the threshold independent of the finite group |
| 1.8 | [rho_formula, relative, sup_ratio, large_groups](Normalize.lean) | Relative asymptotic, supremum over nontrivial groups and joint large-dimension, large-root limit |

## Conventions

[RealizesTree and Exchanges](Family.lean) use the paper's augmented integral complex, indexed by face cardinality. The index d computes reduced homology in degree d−1. [RationalAcyclic](Rational.lean) requires every rational cycle to be a rational boundary. Finite products of cyclic groups represent finite direct sums. Two injective maps specify the removed and added faces before a subset is chosen.

[Minima](Minima.lean) uses labelled vertices Fin n, with all singletons present and dimension exactly d. The predicate admits asks for the torsion subgroup of integral homology. The predicate treeAt asks for the full skeleton, rational acyclicity and the entire prescribed homology group. The minima theorem proves both infima are attained for the groups and dimensions under consideration. In cost, false selects the ordinary minimum and true selects the tree minimum.

## A uniform finite estimate

[Entropy](Entropy.lean) bounds the largest mass of a binomial distribution with integral mean d from below by 1/(4d) using its first moment. [Room](Room.lean) uses a single choice of block size for every group order. Writing α for the inverse of Φ at the d-th root of log₂ of the group order, the proved inequalities for either minimum N are

$$
d^{-1/d} \le \frac{N}{\alpha d} \le 1 + \frac{420}{\sqrt d},\qquad d\ge 2.
$$

The constants are for verification convenience. This development gives no optimality claim for 421 or 420.
