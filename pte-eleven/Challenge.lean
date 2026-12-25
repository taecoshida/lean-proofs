module

public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

/-!
# Local minima of the size-eleven ideal Prouhet–Tarry–Escott constant

Let `A` and `B` be multisets of eleven `p`-adic integers. Suppose that the monic polynomials with
these multisets of roots differ by a nonzero constant `c`. In characteristic zero this is the same
as saying that `A ≠ B` and that `A` and `B` have equal power sums of orders one through ten. (This
reformulation, by Newton's identities, is background and is not one of the compared statements.)

The theorems below determine the least possible `p`-adic valuation of `c`:

* it is `11` for `p = 2`;
* it is `6` for `p = 3`;
* it is `3` for `p = 5` and `2` for `p = 7`.

For integer multisets, `2 ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2` therefore divides the constant. No pair of
integer multisets with this property is known, and nothing is claimed about their existence. The
`p`-adic minima are attained.
-/

open Polynomial

namespace PteEleven

/-- The monic polynomial `∏ (X - a)` whose multiset of roots is `A`. -/
noncomputable def rootPolynomial {R : Type*} [CommRing R] (A : Multiset R) : R[X] :=
  (A.map fun a => X - C a).prod

/-- `A` and `B` have eleven elements each, counted with multiplicity, and the difference of their
root polynomials is the nonzero constant `c`. Repeated elements are allowed. -/
def IsIdealPair {R : Type*} [CommRing R] (A B : Multiset R) (c : R) : Prop :=
  A.card = 11 ∧ B.card = 11 ∧ c ≠ 0 ∧ rootPolynomial A - rootPolynomial B = C c

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The set of `p`-adic valuations of the constants of all pairs of multisets of eleven `p`-adic
integers. -/
def constantValuations (p : ℕ) [Fact p.Prime] : Set ℕ :=
  {v | ∃ (A B : Multiset ℤ_[p]) (c : ℤ_[p]), IsIdealPair A B c ∧ c.valuation = v}

/-- **The dyadic minimum.** The least `2`-adic valuation of the constant is `11`. No symmetry of
the multisets is assumed. -/
theorem dyadic_minimum : IsLeast (constantValuations 2) 11 := by
  sorry

/-- **The triadic minimum.** The least `3`-adic valuation of the constant is `6`. -/
theorem triadic_minimum : IsLeast (constantValuations 3) 6 := by
  sorry

/-- The least `5`-adic valuation of the constant is `3`, and the least `7`-adic valuation is `2`.
The lower bounds were known before. -/
theorem minima_at_five_and_seven :
    IsLeast (constantValuations 5) 3 ∧ IsLeast (constantValuations 7) 2 := by
  sorry

/-- For integer multisets, the constant is divisible by `2 ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2`. This is a
necessary condition. The existence of such integer multisets is an open problem. -/
theorem integer_divisibility (A B : Multiset ℤ) (c : ℤ) (h : IsIdealPair A B c) :
    2 ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 ∣ c := by
  sorry

end PteEleven
