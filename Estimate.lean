module

public import Families
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
Count antichains in a Boolean lattice. The only asymptotic input in the
last theorem is an elementary binomial bound supplied in ZLogLog.lean.
-/
open Finset Real Filter Topology
open scoped Classical
namespace BooleanChains
noncomputable section
variable {n : ℕ}

abbrev Anti (n : ℕ) := {A : Set (V n) // IsAntichain (· ≤ ·) A}
def M (n : ℕ) := Nat.card (Anti n)

theorem central_layer (n : ℕ) : 2 ^ B n ≤ M n := by
  let L := powersetCard (n/2) (univ : V n)
  have h (a : ↥L.powerset) : IsAntichain (· ≤ ·) (a.val : Set (V n)) := by
    intro s hs t ht hne le
    have sub := mem_powerset.mp a.property
    have hs' := (mem_powersetCard.mp (sub hs)).2
    have ht' := (mem_powersetCard.mp (sub ht)).2
    exact hne (eq_of_subset_of_card_le le (by omega))
  let f : ↥L.powerset → Anti n := fun a => ⟨_, h a⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    exact Finset.coe_injective (congrArg Subtype.val e)
  have h' := Nat.card_le_card_of_injective f inj
  have hc : Nat.card ↥L.powerset = 2 ^ B n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset]
    unfold L B
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hc] at h'
  exact h'

theorem drop_top (n : ℕ) :
    M n ≤ 2 * (ac ((univ : Fam n).erase univ)).card := by
  let A := (univ : Fam n)
  let f : Anti n → ↥(ac A) := fun a => ⟨a.val.toFinset, ac_iff.mpr
    ⟨subset_univ _, by simpa using a.property⟩⟩
  have hi : Function.Injective f := by
    intro a b e
    have eq : a.val.toFinset = b.val.toFinset := congrArg Subtype.val e
    apply Subtype.ext
    simpa using congrArg (fun z : Fam n => (z : Set (V n))) eq
  have h₁ : M n ≤ (ac A).card := by
    unfold M
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_injective f hi
  have h₂ : ac (shrink A univ) ⊆ ac (A.erase univ) := by
    intro a ha
    obtain ⟨sub, ant⟩ := ac_iff.mp ha
    exact ac_iff.mpr ⟨fun _ h => (mem_sdiff.mp (sub h)).1,ant⟩
  rw [two_mul]
  exact h₁.trans ((split_ac A univ).trans (Nat.add_le_add_left (card_le_card h₂) _))

private theorem low_real {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8)
    (hn : 1 ≤ n) (k : ℕ) (h : n*k ≤ n*B n + 4*⌊a*n⌋₊*k) :
    (k:ℝ)*log 2 ≤ ((1+8*a)*B n)*log 2 := by
  have K : (n:ℝ)*k ≤ n*(B n:ℝ) + 4*(⌊a*n⌋₊:ℝ)*k := by exact_mod_cast h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have F := Nat.floor_le (show 0 ≤ a*n by positivity)
  have L : (1-4*a)*k ≤ (B n:ℝ) := by
    apply le_of_mul_le_mul_left _ np
    linarith only [K, mul_le_mul_of_nonneg_right F (Nat.cast_nonneg (α := ℝ) k)]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  apply le_of_mul_le_mul_left _ (show 0 < 1-4*a by linarith)
  have g : 0 ≤ 4*a*(1-8*a)*(B n:ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith only [L,g]

private theorem payment {a x y z : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : x^2 = y)
    (hz : a*y ≤ z) (hl : 4 / a^5 ≤ x) : 4 ≤ (a/x)^3 * z^2 := by
  have l := (div_le_iff₀ (by positivity : 0 < a^5)).mp hl
  calc
    (4:ℝ) ≤ x*a^5 := l
    _ = (a/x)^3 * (a*y)^2 := by rw [← hy]; field_simp
    _ ≤ _ := by rw [← hy] at hz ⊢; gcongr

theorem finite_estimate {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8)
    (hn : 1 ≤ n) (hl : 4/a^5 ≤ √(n:ℝ))
    (cb : (4:ℝ)^n ≤ 8 * n * (B n:ℝ)^2) :
    log (M n) ≤ log 2 + (1 + 14*a) * B n * log 2 := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have x := Real.sqrt_pos_of_pos np
  have sqn := Real.sq_sqrt np.le
  have size : (2:ℝ)^n ≤ 3*√(n:ℝ)*B n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, mul_comm n, pow_mul, show (2:ℝ)^2=4 by norm_num,
      mul_pow, mul_pow, sqn]
    linarith only [cb,show 0 ≤ (n:ℝ)*(B n:ℝ)^2 by positivity]
  let A := (univ : Fam n).erase univ
  have proper : ∀ s ∈ A, s.card < n := by
    intro s hs
    have e := card_lt_card (ssubset_univ_iff.mpr (mem_erase.mp hs).1)
    simpa using e
  have cb' : 4 ≤ (a / √(n:ℝ))^3 * ((⌊a*n⌋₊ : ℝ)+1)^2 :=
    payment ha x sqn (Nat.lt_floor_add_one _).le hl
  have cnt := containers ⌊a*n⌋₊ (a / √(n:ℝ)) _ (by positivity) cb'
    (low_real ha ha' hn) A proper
  have bound : (M n : ℝ) ≤ 2 * (ac A).card := by exact_mod_cast drop_top n
  have hmn : 0 < (M n:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < (2:ℕ)^B n by positivity) (central_layer n))
  have leg : (A.card:ℝ) ≤ 2^n := by
    exact_mod_cast (show A.card ≤ 2^n by simpa [V] using card_le_univ A)
  have term : a / √(n:ℝ) * A.card ≤ 3*a*B n := by
    apply (mul_le_mul_of_nonneg_left (leg.trans size) (by positivity : 0 ≤ a/√(n:ℝ))).trans
    apply le_of_eq
    field_simp
  have e := Real.log_le_log hmn (bound.trans (mul_le_mul_of_nonneg_left cnt (by norm_num)))
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at e
  have half : (1:ℝ)/2 ≤ log 2 := by
    have t := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  linarith only [e, term, mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ a * B n)]

end
end BooleanChains
#print axioms BooleanChains.central_layer
#print axioms BooleanChains.finite_estimate
