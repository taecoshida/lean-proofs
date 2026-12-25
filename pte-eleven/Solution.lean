module

public import PteEleven

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions repeat those of `Challenge.lean` verbatim. The proofs reduce the statements to the
development in `PteEleven/`.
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

/-! ## Bridge to the proof development -/

private theorem rootPolynomial_eq {R : Type*} [CommRing R] (A : Multiset R) :
    rootPolynomial A = rootPoly A := rfl

private theorem to_node {p : ℕ} [Fact p.Prime] {A B : Multiset ℤ_[p]} {c : ℤ_[p]}
    (h : IsIdealPair A B c) : Node p 11 c.valuation := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨A, B, 1, 1, c, h1, h2, ⟨1, one_ne_zero, by simp⟩, ⟨1, one_ne_zero, by simp⟩, h3, rfl,
    by rw [mul_one, mul_one]; exact h4⟩

private theorem to_dnode {A B : Multiset ℤ_[2]} {c : ℤ_[2]}
    (h : IsIdealPair A B c) : DNode 11 c.valuation 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨A, B, 1, 1, c, h1, h2, ⟨1, 0, by simp, by simp⟩, ⟨1, 0, by simp, by simp⟩, h3, rfl,
    by rw [mul_one, mul_one]; exact h4⟩

private theorem attained {p : ℕ} [hp : Fact p.Prime] {L : List ℤ} {k : ℕ} {r : Fin 11 → ℤ}
    {d : Fin 11 → ℕ} (hL : L.length = 11) (h : Certificate p L ((p : ℤ) ^ k) 11 r d) :
    k ∈ constantValuations p := by
  obtain ⟨B, hB, e⟩ := exists_partner hL (by norm_num) h
  have hc : (((p : ℤ) ^ k : ℤ) : ℤ_[p]) = (p : ℤ_[p]) ^ k := by push_cast; rfl
  rw [hc] at e
  refine ⟨_, B, (p : ℤ_[p]) ^ k, ⟨by simp [hL], hB,
    pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero), e⟩, ?_⟩
  rw [PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]

private theorem dvd_of_bound (p k : ℕ) [Fact p.Prime]
    (hb : ∀ v ∈ constantValuations p, k ≤ v) {A B : Multiset ℤ} {c : ℤ}
    (h : IsIdealPair A B c) : (p : ℤ) ^ k ∣ c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : (c : ℤ_[p]) ≠ 0 := by exact_mod_cast h3
  have e := congrArg (Polynomial.map (Int.castRingHom ℤ_[p])) h4
  rw [Polynomial.map_sub, rootPolynomial_eq, rootPolynomial_eq, rootPoly_map, rootPoly_map,
    map_C] at e
  have hv := hb _ ⟨_, _, (c : ℤ_[p]), ⟨by rw [Multiset.card_map, h1],
    by rw [Multiset.card_map, h2], hc, e⟩, rfl⟩
  rw [← PadicInt.norm_int_le_pow_iff_dvd (p := p), PadicInt.norm_le_pow_iff_le_valuation _ hc]
  exact hv

/-! ## The compared statements -/

/-- **The dyadic minimum.** The least `2`-adic valuation of the constant is `11`. No symmetry of
the multisets is assumed. -/
theorem dyadic_minimum : IsLeast (constantValuations 2) 11 := by
  constructor
  · exact attained rfl certificate_two
  · rintro v ⟨A, B, c, h, rfl⟩
    exact (to_dnode h).eleven_le

/-- **The triadic minimum.** The least `3`-adic valuation of the constant is `6`. -/
theorem triadic_minimum : IsLeast (constantValuations 3) 6 := by
  constructor
  · exact attained rfl certificate_three
  · rintro v ⟨A, B, c, h, rfl⟩
    exact triadic_le (to_node h)

/-- The least `5`-adic valuation of the constant is `3`, and the least `7`-adic valuation is `2`.
The lower bounds were known before. -/
theorem minima_at_five_and_seven :
    IsLeast (constantValuations 5) 3 ∧ IsLeast (constantValuations 7) 2 := by
  constructor
  · constructor
    · exact attained rfl certificate_five
    · rintro v ⟨A, B, c, h, rfl⟩
      exact pentadic_le (to_node h)
  · constructor
    · exact attained rfl certificate_seven
    · rintro v ⟨A, B, c, h, rfl⟩
      exact heptadic_le (to_node h)

/-- For integer multisets, the constant is divisible by `2 ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2`. This is a
necessary condition. The existence of such integer multisets is an open problem. -/
theorem integer_divisibility (A B : Multiset ℤ) (c : ℤ) (h : IsIdealPair A B c) :
    2 ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 ∣ c := by
  have h2 : (2 : ℤ) ^ 11 ∣ c := by
    exact_mod_cast dvd_of_bound 2 11 (fun v hv => dyadic_minimum.2 hv) h
  have h3 : (3 : ℤ) ^ 6 ∣ c := by
    exact_mod_cast dvd_of_bound 3 6 (fun v hv => triadic_minimum.2 hv) h
  have h5 : (5 : ℤ) ^ 3 ∣ c := by
    exact_mod_cast dvd_of_bound 5 3 (fun v hv => minima_at_five_and_seven.1.2 hv) h
  have h7 : (7 : ℤ) ^ 2 ∣ c := by
    exact_mod_cast dvd_of_bound 7 2 (fun v hv => minima_at_five_and_seven.2.2 hv) h
  have c1 : IsCoprime ((2 : ℤ) ^ 11) (3 ^ 6) := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c2 : IsCoprime ((2 : ℤ) ^ 11 * 3 ^ 6) (5 ^ 3) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c3 : IsCoprime ((2 : ℤ) ^ 11 * 3 ^ 6 * 5 ^ 3) (7 ^ 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  exact c3.mul_dvd (c2.mul_dvd (c1.mul_dvd h2 h3) h5) h7

end PteEleven
