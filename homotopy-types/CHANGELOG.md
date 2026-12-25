# Changes

## 2026-12-25, sixth version

Documentation only. Version 3 of the preprint, [hexagon:2612.07427v3](https://hexagonmath.org/2612.07427v3),
is now public. The README and one sentence in the introductory comment of `Challenge.lean` refer to it. No
definition, statement or proof was changed.

## 2026-12-25, fifth version

Metadata only: `formalization.yaml` now refers to versions 2 and 3 of the preprint and records a second
comparison of the statements with the source by an AI system. No Lean file was changed. Version 3 of the
preprint cites the fourth version of this folder, commit `89811ebbf97f2e6af7b8679792a18a10eb751ef3`,
which has the same Lean files.

## 2026-12-25, fourth version

Added, without changing any earlier statement or proof:

* `realization_many_blocks`, `realization_dimension_two` and `finite_abelian_groups_fixed_dimension` in
  `Challenge.lean` and `Solution.lean`.
* The folder `HomotopyTypes/Blocks/` with their proofs.

`Challenge.lean` imports two more files of Mathlib, for real powers and for prime numbers. The three new
statements belong to version 3 of the preprint, which has not been published yet.

What is verified: the seven statements in `Challenge.lean`, with the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

What is not verified: in addition to the items listed for the second version, the asymptotic results of
version 3 of the preprint on the least number of vertices as the dimension grows.

## 2026-12-25, third version

Documentation only. The metadata, the README and a few comments now refer to version 2 of the
preprint, [hexagon:2612.07427v2](https://hexagonmath.org/2612.07427v2). No definition, statement or
proof was changed. Version 2 of the preprint cites the second version of this folder, commit
`a3bfcd9df0729bb5aedeb5cb009271f505236af5`, which has the same Lean code.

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
