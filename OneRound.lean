module
public import DisjointMarks
public import TrimMean
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

variable [Fintype V]

namespace Packing
variable (h : Packing A w b δ) (ht : 0 ≤ t)
include h ht

theorem mark_probability (hb : 1 ≤ b) (i : E) :
    t * exp (-(t*b)) * w i ≤ avg A w t (fun x => if i ∈ selected A w x then 1 else 0) := by
  by_cases hw : 0 < w i
  · let S := events A (A i)
    let e : E ⊕ V := .inl i
    obtain ⟨v,hv⟩ := card_pos.mp (hb.trans_eq (h.size i).symm : 1 ≤ (A i).card)
    have he : e ∈ S := hits.mpr ⟨v,hv,hv⟩
    have hh : (fun x => if i ∈ selected A w x then (1:ℝ) else 0) =
        (fun x => clear (S.erase e) x - clear S x) := by
      funext x
      have hz : (∀ j ∈ S, x j = false) ↔ x e = false ∧ ∀ j ∈ S.erase e, x j = false := by
        rw [← forall_mem_insert (p:=fun j => x j = false),insert_erase he]
      simp only [selected_iff,hw,true_and,clear,hz]
      change (if x e = true ∧ ∀ j ∈ S.erase e, x j = false then (1:ℝ) else 0) = _
      cases hx : x e <;> by_cases ho : ∀ j ∈ S.erase e, x j = false <;>
        simp only [ho] <;> norm_num
    have hm : avg A w t (clear (S.erase e)) = avg A w t (clear S) * exp (t*w i) := by
      rw [avg,mean_clear,mean_clear,← exp_add]
      congr 1
      have hsum := sum_erase_add _ (rates A w t) he
      change (∑ j ∈ S.erase e, rates A w t j) + t * w i = _ at hsum
      linarith
    rw [hh,lin_sub,hm,← mul_sub_one]
    calc
      _ = exp (-(t*b)) * (t*w i) := by ring
      _ ≤ _ := mul_le_mul (h.survives ht i) (by linarith [Real.add_one_le_exp (t*w i)])
        (mul_nonneg ht hw.le) ((exp_pos _).le.trans (h.survives ht i))
  have hz := (h.nonneg i).antisymm (not_lt.mp hw)
  simp only [selected_iff,hw,false_and,ite_false]
  rw [← hz,mul_zero]
  exact le_of_eq (const (rates A w t) 0).symm

theorem hits_mean (hb : 1 ≤ b) :
    t * exp (-(t*b)) * (∑ i, w i) ≤ avg A w t (fun x => ((selected A w x).card : ℝ)) := by
  have hh := sum_le_sum (s:=univ) (fun i _ => h.mark_probability ht hb i)
  rw [← mul_sum,← lin_sum _ _ (fun i x => if i ∈ selected A w x then (1:ℝ) else 0)] at hh
  simpa using hh

theorem gain (hb : 1 ≤ b) {a c : ℝ} (ha : 0 < a) (hd : varianceFactor b t * δ ≤ a^2)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ x, (t * exp (-(t*b)) + c * exp (-t)) * (∑ i, w i) - factor b t * a * Fintype.card V ≤
      ((selected A w x).card : ℝ) + c * (∑ i, trimmed A w b t x i) := by
  obtain ⟨x,hx⟩ := choose_mean _ (h.nonneg_rate ht)
    (fun x => ((selected A w x).card : ℝ) + c * (∑ i, trimmed A w b t x i))
  refine ⟨x,le_trans ?_ hx⟩
  rw [lin_add,lin_mul]
  have hk := mul_le_of_le_one_left (show 0 ≤ factor b t * a * Fintype.card V from
    mul_nonneg (mul_nonneg (factor_pos b t).le ha.le) (by positivity)) hc'
  refine le_trans ?_ (add_le_add (h.hits_mean ht hb)
    (mul_le_mul_of_nonneg_left (h.retained ht ha hd) hc))
  linarith

#print axioms gain
end Packing
end
end Nibble
