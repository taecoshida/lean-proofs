# Kochen–Specker colorability of S₃(6): Lean 4 proof

This repository contains a complete Lean 4 proof of the following theorem.

> Let S₃(6) be the set of directions in ℚ³ spanned by primitive integer vectors v with v₁² + v₂² + v₃² = 2ᵃ3ᵇ for some a, b ≥ 0. There is a map c : S₃(6) → {0, 1} such that c(u) + c(v) + c(w) = 1 for any three pairwise orthogonal directions u, v, w in S₃(6).

- **Author:** Tae Coshida, Independent Researcher, [ORCID 0009-0005-8592-8389](https://orcid.org/0009-0005-8592-8389)
- **Paper:** *Kochen–Specker colorability of the rational directions of norm 2ᵃ3ᵇ* — [hexagon:2612.08086v1](https://hexagonmath.org/2612.08086v1)
- **Status:** preprint. No human expert has reviewed the paper or this development.
- **AI use:** the proofs and the code were produced with generative AI. See [docs/AI_USE_AND_PROVENANCE.md](docs/AI_USE_AND_PROVENANCE.md).

## The theorem in Lean

The final theorems are in `PHYSICS_NOGO_C01_LEAN_R2_MAIN.lean`, in the namespace `KSProbe`. None of them has hypotheses.

| Theorem | Content |
|---|---|
| `T1_full` | The theorem, as the proposition `T1Statement` |
| `T1_full_explicit` | The same, with all definitions of this project unfolded |
| `T1_elementary` | A version for integer vectors that does not use projective space |

`T1Statement` is defined in `PHYSICS_NOGO_C01_LEAN_R1_STATEMENT.lean`. To judge whether the formal statement says what is claimed, it is enough to read `T1_full_explicit` or `T1_elementary`.

## Files

| File | Content |
|---|---|
| `..._R1_STATEMENT.lean` | Statement of the theorem; colorings of groups; from directions to rotations |
| `..._R1_LOCAL.lean` | The finite groups O, K, D and the local extension lemmas |
| `..._R1_TREE.lean` | Colorings along a tree, under the hypothesis `ArithmeticTree` |
| `..._R2_HEIGHT.lean` | The height function; congruences modulo 3, 4 and 9 |
| `..._R2_COSETTREE.lean` | The coset graph is a tree; proof of `ArithmeticTree` |
| `..._R2_MAIN.lean` | The final theorems |
| `..._R1_CHECKS.lean`, `..._R2_CHECKS.lean` | Tests of the definitions; not used in the proof |
| `docs/LEAN_MAPPING.csv` | Statements of the paper and the corresponding declarations |
| `logs/` | Logs of two verification runs |

**Some comments in the R1 files are out of date.** The development was written in two stages. In the first stage the existence of the tree was still a hypothesis, and comments such as "T1 IS NOT PROVED IN THIS PROJECT" describe that stage. The second stage (the R2 files) proves the hypothesis, and with it the theorem. The files are kept exactly as they were verified, and so these comments were not changed.

## How to check the proof

```
lake exe cache get
lake build
```

`bash verify.sh` repeats the build, searches for forbidden words, and runs two checkers. Details are in [REPRODUCTION.md](REPRODUCTION.md).

| Check | Result (both runs) |
|---|---|
| Build of all 8 modules | no errors |
| `sorry`, own axioms, `native_decide` | none |
| Axioms of the final theorems | `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` | 8 of 8 modules accepted |
| `nanoda` (independent kernel) | 24,408 declarations, 0 type errors |
| Refuted false variants | 12 of 12 |

Known messages, which are not errors of the proof:
- The build prints warnings. The log of the independent run has 446 lines with warnings: 422 repeat a notice about the import of Mathlib, and 24 concern style or deprecated names.
- `nanoda` reports one pretty-printer error, "Unable to print axioms". It concerns the output and not the type check. The axioms are determined by `#print axioms` in Lean.

## What is not formalized

The development proves the main theorem, and not the whole paper. In particular it does not contain:
- Remark 8.7 of the paper, which passes from S₃(6) to the symmetric idempotent matrices over ℤ[1/6];
- Section 10 and Appendix A, the comparison with the Bruhat–Tits tree;
- Remark 8.5, that the proof can be carried out without the axiom of choice. The Lean proof uses `Classical.choice`.

`S30_not_colorable` and `all_directions_not_colorable` in the test files are known results and not new. They show that the same statement is false for larger sets of directions.

## Relation to the literature

- The theorem, together with Remark 8.7 of the paper, answers Question 3.8(B) of Ben-Zvi, Ma and Reyes ([arXiv:1509.03618](https://arxiv.org/abs/1509.03618)) in the affirmative.
- It decides the case d = 3, N = 6 of Question 2 of Cortez, Morales and Reyes ([arXiv:2211.13216](https://arxiv.org/abs/2211.13216)): S₃(6) is not uncolorable.
- No earlier solution was found in a limited search. No claim of priority is made.
- The result concerns a restricted set of directions. It does not contradict the Kochen–Specker theorem, and no consequence for physical laws or experiments is claimed.

## License

Copyright 2026 Tae Coshida. The code (`*.lean`, `verify.sh`, configuration files) is licensed under the Apache License 2.0, see [LICENSE](LICENSE). The documentation and the logs are licensed under CC BY 4.0, see [LICENSE-DOCS.md](LICENSE-DOCS.md).
