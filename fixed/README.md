# Sparse matrices and torsion in fixed dimension

[2612.08097v1](https://hexagonmath.org/2612.08097v1). Run `bash verification/fixed.sh` from the repository root. The script rebuilds the homotopy-types project, its exchange extension, RankGap and the 19 files here. All conclusions below are unconditional under the mathematical hypotheses of the cited statements.

## What is covered

- [Coker](Coker.lean), [RankChange](RankChange.lean) and [RankLoss](RankLoss.lean) prove parts (a) and (b) of the exact torsion identity lemma. The proof uses a splitting over the integers and right exactness of tensor product. The comparison is with the actual simplicial boundary between chain subgroups.
- [Sparse](Sparse.lean) proves the sparse matrix rank theorem with the stated constants, for rectangular matrices over **every field**. [SparseGeneral](SparseGeneral.lean) removes the independence assumption by retaining a column basis over the rationals.
- [ChainMatrix](ChainMatrix.lean), [IncidenceLoss](IncidenceLoss.lean) and [RootRank](RootRank.lean) give the coordinate and rank comparisons for a simplicial complex.
- [Elementary](Elementary.lean) gives the bound on the number of generators modulo any prime and the bounds on both minima for elementary abelian groups. [Slow](Slow.lean) proves the normalized lower bound for every positive rank r at p = 2, which is stronger than the corresponding liminf estimate.

## Proof of the sparse rank theorem

The proof replaces random priorities with a deterministic deletion identity. The integral in [PivotMass](PivotMass.lean) is the probability that a column is a pivot. For a fixed column, sum its losses over all choices of a column whose incident rows are deleted. Integration of the derivative of x times the product of the failure factors gives exactly one for a nonempty column. The overlap hypothesis is used in [Deletion](Deletion.lean). Thus some deletion has total loss at most one, and the deleted rows contribute at least one to the rank. This proves [the pivot bound](PivotRank.lean) by induction.

[PivotFactors](PivotFactors.lean), [MassBounds](MassBounds.lean) and [RowBounds](RowBounds.lean) evaluate the integrals, prove monotonicity using a product of increasing factors, and establish the two lower estimates. [Seven](Seven.lean) verifies the three critical regimes by rational inequalities. [Selection](Selection.lean) and [BlocksRank](BlocksRank.lean) implement row selection and the rank argument using the kernel of a coordinate projection.

The elementary abelian bound alone does not prove the nonexistence of a universal limit. That conclusion also needs a family with larger torsion density. Packing limits are a separate assertion.
