# Simultaneous face exchanges with an explicit vertex count

Run `bash verification/program.sh` for the Lean proofs extending [2612.08098v1](https://hexagonmath.org/2612.08098v1). Let m ≥ 2 be the number of targets and put

    B = sum over i of floor(log₂ |G_i|)
    N = d + 100 (m+1) (1+k+B).

For **every n ≥ N** and d ≥ 2, [SizedConsequences](SizedConsequences.lean) proves the profile criterion with prescribed common torsion and deficit, the minimum deficit at k equal to the profile diameter, and for a pair the optimal exchange path and the isometric cube. [SizedFamily](SizedFamily.lean) proves the stronger all-subset homology statement when k > 0, on the same vertex set. For k = 0 the coincident construction fits the same bound. These results have no geometric input.

The proof also gives a uniform varying-family limit in the sublinear regime. If the maximum L of the base-two logarithms of the group orders is positive, then the optimum satisfies

    N_d ≤ d + 100 (m+1) (m+2) L.

The theorem `sublinear` gives the leading term of Corollary C3 uniformly over all families of fixed size with L bounded by any given function o(d). The paper covers much larger groups. This linear overhead does not prove the binomial capacity regime, the full uniform limit or the general fixed-dimension upper bound in that corollary.

## Construction

* [ShortFactors](ShortFactors.lean) truncates the invariant factors using the group order. [ShortArrays](ShortArrays.lean) rounds the length up to a multiple of k and transposes the index array. The number of permanent relations is at most B+k.
* [BoundedStep](BoundedStep.lean) refines the subtraction and initialization proofs from [simultaneous](../simultaneous/) with explicit vertex bounds. [BinaryBudget](BinaryBudget.lean) computes multiples with at most 12 new vertices per binary digit after the initial one. Doubling reuses the existing edge. Three more vertices give a distinct output even for repeated vectors.
* [ColumnBits](ColumnBits.lean) bounds each optional coefficient at row t by the corresponding invariant factor, with a final unit coefficient. [TotalBudget](TotalBudget.lean) sums the charges for **all** permanent and optional columns. [SizedFamily](SizedFamily.lean) applies the integral homology calculation to the actual full-skeleton complexes.
