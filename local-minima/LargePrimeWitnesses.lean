import Solution

/-!
2612.03780v1, Section 4. Hensel certificates giving valuation one at
11, 13, 17 and 19. These are upper bounds only. The obstructions to
valuation zero at these primes are independent mathematical questions.
-/
namespace PteEleven.LargePrimes

def roots : List ℤ := [0,1,2,3,4,5,6,7,8,9,10]
def centers : Fin 11 → ℤ := fun i => i.val
def depths : Fin 11 → ℕ := fun _ => 0

theorem witness (p : ℕ) [hp : Fact p.Prime]
    (cert : Certificate p roots p 11 centers depths) : 1 ∈ constantValuations p := by
  obtain ⟨B, hB, h⟩ := exists_partner (L := roots) (n := 11) rfl (by decide) cert
  rw [Int.cast_natCast] at h
  refine ⟨_, B, (p : ℤ_[p]), ⟨by simp [roots], hB, by exact_mod_cast hp.out.ne_zero, h⟩, ?_⟩
  exact PadicInt.valuation_p

instance : Fact (Nat.Prime 11) := ⟨by decide⟩
instance : Fact (Nat.Prime 13) := ⟨by decide⟩
instance : Fact (Nat.Prime 17) := ⟨by decide⟩
instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem attainment :
    1 ∈ constantValuations 11 ∧ 1 ∈ constantValuations 13 ∧
    1 ∈ constantValuations 17 ∧ 1 ∈ constantValuations 19 :=
  ⟨witness 11 (by decide +kernel), witness 13 (by decide +kernel),
    witness 17 (by decide +kernel), witness 19 (by decide +kernel)⟩

/-- For any multiple of a listed prime, the same centers certify splitting. -/
theorem prescribed {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19)
    (c : ℤ) (hc : (p : ℤ) ∣ c) :
    ∃ B : Multiset ℤ_[p], B.card = 11 ∧
      rootPoly ((roots : Multiset ℤ).map (Int.cast : ℤ → ℤ_[p])) - rootPoly B =
        Polynomial.C (c : ℤ_[p]) := by
  have base : Certificate p roots p 11 centers depths := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel
  apply exists_partner (r := centers) (d := depths) (L := roots) rfl (by decide)
  refine ⟨fun i => ⟨?_, (base.1 i).2⟩, base.2⟩
  have h := (base.1 i).1
  simp only [depths, mul_zero, zero_add, pow_one] at h ⊢
  exact dvd_sub ((dvd_sub_left (dvd_refl (p:ℤ))).mp h) hc

theorem mod_eleven_contradiction (b t : ZMod 11) (hb : b ≠ 0)
    (e₂ : -b^2 / 2 - t*b = 0) (e₃ : -b^3 / 3 - t*b^2 = 0) : False := by
  have h : b^3 = 0 := by
    have h₂ := (div_eq_iff (by decide : (2 : ZMod 11) ≠ 0)).mp (sub_eq_zero.mp e₂)
    have h₃ := (div_eq_iff (by decide : (3 : ZMod 11) ≠ 0)).mp (sub_eq_zero.mp e₃)
    linear_combination -3 * b * h₂ + 2 * h₃
  exact pow_ne_zero 3 hb h

end PteEleven.LargePrimes
#print axioms PteEleven.LargePrimes.attainment
#print axioms PteEleven.LargePrimes.prescribed
#print axioms PteEleven.LargePrimes.mod_eleven_contradiction
