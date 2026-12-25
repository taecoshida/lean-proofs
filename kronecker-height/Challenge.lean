module

@[expose] public section

/-!
# Exact extremal heights of integer kernels under Kronecker products

For an integer matrix `A` with a nonzero integer kernel vector, its *kernel height* `h(A)` is the
least maximum absolute value of the coordinates of a nonzero integer vector `x` with `A x = 0`.
Equivalently, `h(A)` is the largest `q` for which `x ↦ A x` is injective on `{0, …, q - 1}ⁿ`;
this equivalence is background and is not one of the compared statements.

Two results are stated.

* `exact_extremal_height`: for `1 ≤ H ≤ J`, the maximum of `h(A ⊗ B)` over all integer matrices
  of all finite sizes with `h(A) = H` and `h(B) = J` is the explicit number `extremalHeight H J`.
  It is attained by 0-1 matrices with at most three ones in each row.
* `square_height_spectrum`: for `H ≥ 2`, the values of `h(A ⊗ A)` with `h(A) = H` are exactly
  `1, …, ⌊H / 2⌋`, and all of them occur for 0-1 matrices of size `2H × (2H + 1)`.

Only Lean core is imported. All definitions used in the statements are in this file.
-/

namespace KroneckerHeight

/-- Integer matrices with `m` rows and `n` columns. -/
abbrev IntMatrix (m n : Nat) := Fin m → Fin n → Int

/-- The sum `f 0 + f 1 + ⋯ + f (n - 1)`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

/-- `x` is an integer kernel vector of `A`, that is, `A x = 0`. -/
def InKernel {m n : Nat} (A : IntMatrix m n) (x : Fin n → Int) : Prop :=
  ∀ r, finSum (fun c => A r c * x c) = 0

/-- `A` has a nonzero integer kernel vector all of whose coordinates have absolute value at
most `b`. -/
def HasKernelVectorOfNormAtMost {m n : Nat} (A : IntMatrix m n) (b : Nat) : Prop :=
  ∃ x : Fin n → Int, InKernel A x ∧ (∃ c, x c ≠ 0) ∧ ∀ c, (x c).natAbs ≤ b

/-- `h(A) = h`: the integer kernel of `A` is nontrivial, and `h` is the least maximum norm of a
nonzero integer kernel vector. -/
def HasKernelHeight {m n : Nat} (A : IntMatrix m n) (h : Nat) : Prop :=
  HasKernelVectorOfNormAtMost A h ∧ ∀ b, HasKernelVectorOfNormAtMost A b → h ≤ b

/-- The quotient `⌊c / q⌋` of an index `c < n * q`, as an index below `n`. -/
def blockIndex {n q : Nat} (c : Fin (n * q)) : Fin n :=
  ⟨c.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm n q ▸ c.isLt)⟩

/-- The remainder `c mod q` of an index `c < n * q`, as an index below `q`. -/
def innerIndex {n q : Nat} (c : Fin (n * q)) : Fin q :=
  ⟨c.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    have := c.isLt; simp [h] at this)⟩

/-- The usual Kronecker product `A ⊗ B`. Its entry in row `r` and column `c` is
`A (⌊r / p⌋, ⌊c / q⌋) * B (r mod p, c mod q)`. -/
def kronecker {m n p q : Nat} (A : IntMatrix m n) (B : IntMatrix p q) :
    IntMatrix (m * p) (n * q) :=
  fun r c => A (blockIndex r) (blockIndex c) * B (innerIndex r) (innerIndex c)

/-- Every entry of `A` is `0` or `1`. -/
def IsBinary {m n : Nat} (A : IntMatrix m n) : Prop := ∀ r c, A r c = 0 ∨ A r c = 1

/-- Every row sum of `A` is at most three. For a 0-1 matrix this says that every row contains at
most three ones. -/
def RowSumsAtMostThree {m n : Nat} (A : IntMatrix m n) : Prop := ∀ r, finSum (A r) ≤ 3

/-- The exceptional pairs `H ≤ J`: `J = 2L` is even with `J ≤ 2H`, and either `L` is odd and
`4H ≤ 5L`, or `L` is divisible by three and `H = L`. Here `L = J / 2`. -/
def Exceptional (H J : Nat) : Prop :=
  J % 2 = 0 ∧ J ≤ 2 * H ∧
    ((J / 2 % 2 = 1 ∧ 4 * H ≤ 5 * (J / 2)) ∨ (J / 2 % 3 = 0 ∧ H = J / 2))

instance (H J : Nat) : Decidable (Exceptional H J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The closed formula for the maximum: `1` if `H = 1`; otherwise `U = min(H, ⌊J / 2⌋)`, lowered
by one exactly for the exceptional pairs. -/
def extremalHeight (H J : Nat) : Nat :=
  if H = 1 then 1
  else if Exceptional H J then min H (J / 2) - 1
  else min H (J / 2)

/-- **Exact extremal height.** Let `1 ≤ H ≤ J`.

First, there are 0-1 matrices `A` of size `2H × (2H + 1)` and `B` of size `2J × (2J + 1)`, with at
most three ones in each row, such that `h(A) = H`, `h(B) = J` and
`h(A ⊗ B) = extremalHeight H J`.

Second, for integer matrices `A`, `B` of arbitrary finite sizes with `h(A) = H` and `h(B) = J`,
the height `h(A ⊗ B)` exists and is at most `extremalHeight H J`. -/
theorem exact_extremal_height (H J : Nat) (hH : 1 ≤ H) (hHJ : H ≤ J) :
    (∃ (A : IntMatrix (2 * H) (2 * H + 1)) (B : IntMatrix (2 * J) (2 * J + 1)),
      IsBinary A ∧ RowSumsAtMostThree A ∧ IsBinary B ∧ RowSumsAtMostThree B ∧
      HasKernelHeight A H ∧ HasKernelHeight B J ∧
      HasKernelHeight (kronecker A B) (extremalHeight H J)) ∧
    ∀ (m n p q : Nat) (A : IntMatrix m n) (B : IntMatrix p q),
      HasKernelHeight A H → HasKernelHeight B J →
      ∃ d, HasKernelHeight (kronecker A B) d ∧ d ≤ extremalHeight H J := by
  sorry

/-- **Heights of Kronecker squares.** Let `H ≥ 2`.

First, a number `K` is the height of `A ⊗ A` for some integer matrix `A` of some finite size with
`h(A) = H` if and only if `1 ≤ K ≤ ⌊H / 2⌋`.

Second, every such `K` occurs for a 0-1 matrix `A` of size `2H × (2H + 1)`. -/
theorem square_height_spectrum (H K : Nat) (hH : 2 ≤ H) :
    ((∃ (m n : Nat) (A : IntMatrix m n),
        HasKernelHeight A H ∧ HasKernelHeight (kronecker A A) K) ↔ 1 ≤ K ∧ K ≤ H / 2) ∧
    (1 ≤ K → K ≤ H / 2 →
      ∃ A : IntMatrix (2 * H) (2 * H + 1),
        IsBinary A ∧ HasKernelHeight A H ∧ HasKernelHeight (kronecker A A) K) := by
  sorry

end KroneckerHeight
