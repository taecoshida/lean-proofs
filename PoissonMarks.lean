module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
@[expose] public section

/-! Finite independent marks. Only the event of at least one mark is needed. -/
open Finset Real
open scoped Classical
namespace Nibble
noncomputable section

variable {I : Type} [Fintype I] (r : I → ℝ)
def prob (i : I) (u : Bool) := if u then 1 - exp (-r i) else exp (-r i)
def weight (x : I → Bool) := ∏ i, prob r i (x i)

def mean : ((I → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, weight r x * f x
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_left_comm]

def clear (s : Finset I) (x : I → Bool) : ℝ :=
  if ∀ i ∈ s, x i = false then 1 else 0

theorem clear_zero_one (s : Finset I) (x : I → Bool) : clear s x = 0 ∨ clear s x = 1 := by
  unfold clear
  split <;> simp

theorem clear_union [DecidableEq I] (s t : Finset I) (x : I → Bool) : clear (s ∪ t) x = clear s x * clear t x := by
  have h : (∀ i ∈ s ∪ t, x i = false) ↔ (∀ i ∈ s, x i = false) ∧ (∀ i ∈ t, x i = false) :=
    by simp [or_imp,forall_and]
  unfold clear
  simp only [h]
  split_ifs <;> simp_all

theorem mean_clear (s : Finset I) :
    mean r (clear s) = exp (-(∑ i ∈ s, r i)) := by
  let f (i : I) (a : Bool) := if i ∈ s ∧ a = true then (0:ℝ) else prob r i a
  have e (x : I → Bool) : weight r x * clear s x = ∏ i, f i (x i) := by
    by_cases h : ∀ i ∈ s, x i = false
    · rw [clear,ite_eq_left h,mul_one]
      apply prod_congr rfl
      intro i _
      exact (ite_eq_right (fun he => Bool.false_ne_true ((h i he.1).symm.trans he.2))).symm
    rw [clear,ite_eq_right h,mul_zero]
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hx] : f i (x i) = 0)).symm
  change ∑ x, weight r x * clear s x = _
  simp_rw [e]
  rw [← Fintype.prod_sum]
  have h (i : I) : ∑ a, f i a = exp (if i ∈ s then -r i else 0) := by
    by_cases hi : i ∈ s <;> simp [f,hi,prob]
  simp_rw [h]
  rw [← Real.exp_sum,← sum_filter]
  simp [sum_neg_distrib]

theorem const (c : ℝ) : mean r (fun _ => c) = c := by
  have h : mean r (fun _ => 1) = 1 := by
    have e : clear (∅ : Finset I) = fun _ => 1 := by ext; simp [clear]
    simpa [e] using mean_clear r ∅
  change ∑ x, weight r x * 1 = 1 at h
  simp only [mul_one] at h
  change ∑ x, weight r x * c = _
  rw [← sum_mul,h,one_mul]

theorem mono (hr : ∀ i, 0 ≤ r i) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : mean r f ≤ mean r g := by
  have hp (x : I → Bool) : 0 ≤ weight r x := by
    apply prod_nonneg
    intro i _
    unfold prob
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr i)))
    exact (exp_pos _).le
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x))

theorem mean_sum {J : Type} (s : Finset J) (f : J → (I → Bool) → ℝ) :
    mean r (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean r (f i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp

theorem mean_mul (c : ℝ) (f : (I → Bool) → ℝ) :
    mean r (fun x => c * f x) = c * mean r f := map_smul (mean r) c f

theorem choose_mean (hr : ∀ i, 0 ≤ r i) (f : (I → Bool) → ℝ) : ∃ x, mean r f ≤ f x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,(mono r hr (fun y => hx y (mem_univ y))).trans_eq (const r (f x))⟩

end
end Nibble
#print axioms Nibble.mean_clear
#print axioms Nibble.choose_mean
