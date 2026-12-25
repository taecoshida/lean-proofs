# Exact extremal heights of integer kernels under Kronecker products

Lean 4 formalization of the two theorems of the preprint
[hexagon:2612.03617v2](https://hexagonmath.org/abs/2612.03617) by Tae Coshida.

## Results

For an integer matrix `A` with a nonzero integer kernel vector, let `h(A)` be the least maximum norm
of such a vector. Equivalently, `h(A)` is the largest `q` such that `x ↦ Ax` is injective on
vectors with entries in `{0, …, q-1}`. This links the invariant to detecting matrices.

**Theorem 1** (`KroneckerHeight.exact_extremal_height`). Let `1 ≤ H ≤ J`. The maximum of `h(A ⊗ B)`
over all integer matrices with `h(A) = H` and `h(B) = J` is

- `1` if `H = 1`;
- `min(H, ⌊J/2⌋) - 1` if `H ≥ 2`, `J = 2L ≤ 2H`, and either `L` is odd with `4H ≤ 5L`, or `3 ∣ L` with `H = L`;
- `min(H, ⌊J/2⌋)` otherwise.

It is attained by 0-1 matrices of sizes `2H × (2H+1)` and `2J × (2J+1)` with at most three ones per
row. For example, the maximum is 4 for `(H, J) = (6, 10)` and 5 for `(7, 10)`.

**Theorem 2** (`KroneckerHeight.square_height_spectrum`). For `H ≥ 2`, the values of `h(A ⊗ A)` with
`h(A) = H` are exactly `1, …, ⌊H/2⌋`. All occur for 0-1 matrices of size `2H × (2H+1)`.

The full set of values of `h(A ⊗ B)` for unequal heights is not determined.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | The definitions and the two statements. Imports Lean core only. |
| `Solution.lean` | The same statements with proofs, and the bridge to the development. |
| `KroneckerHeight/` | The proof development. It uses Lean's `Std` library and does not use Mathlib. |
| `comparator.json`, `formalization.yaml` | Palomar configuration and metadata. |

## Check

```sh
lake build
lake comparator
```

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Status and attribution

The source is an unrefereed preprint. Neither it nor this formalization has been peer reviewed by a
human. Novelty is not established and no priority is claimed; the literature search was limited, and
two related papers (Mow 2009; Li and Liu 2016) were consulted only through their abstracts.

Tae Coshida directed the project and is responsible for it, and has not personally verified the
proof. OpenAI ChatGPT research tools carried out most of the discovery, proof development, original
formalization and drafting. Anthropic Claude ported the
[earlier Lean 4.37.0 development](https://github.com/taecoshida/mathematical-discoveries/tree/b206f945086f7b9a2034b47136317919123115ea/results/2026-12-18-it-a2-kronecker-height-r11)
to the module system and wrote the statement layer and the bridge.

Licence: MIT.
