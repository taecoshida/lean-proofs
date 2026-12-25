# Local minima of the size-eleven ideal Prouhet–Tarry–Escott constant

Lean 4 formalization of the cases p = 2, 3, 5, 7 of Theorem 1 of the preprint
[hexagon:2612.03780v1](https://hexagonmath.org/abs/2612.03780) by Tae Coshida.

## Results

Let `A` and `B` be multisets of eleven `p`-adic integers, and suppose that
`∏ (X - a) - ∏ (X - b)` is a nonzero constant `C`. Equivalently, `A ≠ B` and the two multisets have
equal power sums of orders 1, …, 10. The least possible valuation of `C` is as follows.

| p | minimum of v_p(C) | Lean theorem |
| --- | --- | --- |
| 2 | 11 | `PteEleven.dyadic_minimum` |
| 3 | 6 | `PteEleven.triadic_minimum` |
| 5 | 3 | `PteEleven.minima_at_five_and_seven` |
| 7 | 2 | `PteEleven.minima_at_five_and_seven` |

No symmetry is assumed and repeated elements are allowed. Each value is attained. Consequently
`2^11 · 3^6 · 5^3 · 7^2` divides `C` for integer multisets (`PteEleven.integer_divisibility`).
Whether such integer multisets exist is an open problem.

## Relation to earlier work

Coppersmith, Mossinghoff, Scheinerman and VanderKam ([arXiv:2304.11254](https://arxiv.org/abs/2304.11254),
Table 1) give a divisor with exponents 8, 4, 3, 2 at 2, 3, 5, 7, so the lower bounds at 5 and 7 are
known. Niedbala Giraudin ([hexagon:2611.00057](https://hexagonmath.org/2611.00057v1)) treats the
dyadic minimum for symmetric pairs. Novelty of the unrestricted dyadic and triadic minima is not
established, and no priority is claimed.

## Not covered

The cases p = 11, 13, 17, 19 and the simultaneous local criterion of the paper are not formalized.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | The definitions and the four statements. Imports Mathlib only. |
| `Solution.lean` | The same statements with proofs. |
| `PteEleven/Basic.lean` | Roots in balls, and the step from one depth to the next. |
| `PteEleven/Dyadic.lean` | The lower bound at 2, including the argument modulo four. |
| `PteEleven/OddPrimes.lean` | The lower bounds at 3, 5 and 7. |
| `PteEleven/Witness.lean` | Examples attaining the minima, by Hensel lifting. |

## Check

```sh
lake exe cache get
lake build
lake comparator
```

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Status and attribution

The source is an unrefereed preprint. Neither it nor this formalization has been peer reviewed by a
human. Tae Coshida directed the project and is responsible for it; no complete human verification of
the proof is claimed. OpenAI ChatGPT research tools carried out most of the discovery and drafting
of the paper. Anthropic Claude wrote this Lean development.

Licence: MIT.
