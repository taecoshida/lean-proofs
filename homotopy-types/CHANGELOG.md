# Changes

## 2026-12-25, second version

Added, without changing any earlier statement or proof:

* `SimplicialRealization.realization_all_dimensions` in `Challenge.lean` and `Solution.lean`: the
  realization theorem for every `d` with `3 ≤ d ≤ n − 13`.
* `HomotopyTypes/General.lean`, with its proof. It uses the same construction and the same lemmas.

The definitions and the statements and proofs of `realization`, `realization_of_source` and
`many_homology_groups` are identical to those of the first version. In the introductory comment of
`Challenge.lean`, one sentence was reworded and one item was added.

What is verified: the four statements in `Challenge.lean`, with the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

What is not verified: the number of `d`-dimensional faces, the exchange of single facets, the homotopy
invariance of homology, the upper bound for the number of homotopy types, and all asymptotic
statements. No human review has taken place.

## 2026-12-25, first version

Commit `78dd1800ec531f5e3e55c6ed85e43b5295838691`: `realization`, `realization_of_source` and
`many_homology_groups`.
