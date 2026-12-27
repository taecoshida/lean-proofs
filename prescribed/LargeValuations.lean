import Scale
import Mathlib.Data.Nat.Prime.Factorial

/-! One residue pattern for every prime divisor at least eleven. -/
namespace PteEleven
open LargePrimes

theorem consecutive {p : ℕ} [hp : Fact p.Prime] (h : 11 ≤ p) {c : ℤ} (hc : (p:ℤ) ∣ c) :
    Certificate p roots c 11 centers depths := by
  have hn : ¬ (p:ℤ) ∣ (Nat.factorial 10:ℤ) := by
    exact_mod_cast (mt hp.out.dvd_factorial.mp (by omega : ¬ p ≤ 10))
  have hr : ∀ i, value (centers i) roots = 0 := by decide +kernel
  have ht : ∀ i, slope (centers i) roots ∣ (Nat.factorial 10:ℤ) := by decide +kernel
  have hd : ∀ i j, i ≠ j → centers i - centers j ∣ (Nat.factorial 10:ℤ) := by decide +kernel
  constructor
  · intro i
    simp only [depths,mul_zero,zero_add,pow_one,pow_zero,hr,zero_sub]
    exact ⟨dvd_neg.mpr hc,one_dvd _,fun he => hn (he.trans (ht i))⟩
  · intro i j hij
    simp only [depths,min_self,zero_add,pow_one]
    exact fun he => hn (he.trans (hd i j hij))

theorem large_lift {p : ℕ} [Fact p.Prime] (h : 11 ≤ p) {c : ℤ} (hc : (p:ℤ) ∣ c)
    (b : Fin 11 → ℤ) (hb : ∀ i, centers i ≡ b i [ZMOD (p:ℤ)]) : splitsAt p (List.ofFn b) c := by
  have t : List.Forall₂ (Int.ModEq ((p:ℤ)^1)) roots (List.ofFn b) := by
    rw [pow_one,show roots = List.ofFn centers by decide +kernel,List.forall₂_iff_get]
    refine ⟨by simp,?_⟩
    intro i hi hi'
    rw [List.get_ofFn,List.get_ofFn]; exact hb _
  exact distinct_partner (by simp) (by decide)
    (move_cert (consecutive h hc) (by decide) t (.refl _))
end PteEleven
#print axioms PteEleven.large_lift
