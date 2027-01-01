module
public import Trim
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}


def selected (A : E → Finset V) (w : E → ℝ) (x : State V E) :=
  univ.filter (fun i => 0 < w i ∧ x (.inl i) = true ∧
    ∀ j ∈ (events A (A i)).erase (.inl i), x j = false)

def Matching (A : E → Finset V) (w : E → ℝ) (M : Finset E) : Prop :=
  (∀ i ∈ M, 0 < w i) ∧ ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (A i) (A j)

theorem selected_iff {i : E} {x : State V E} :
    i ∈ selected A w x ↔ 0 < w i ∧ x (.inl i) = true ∧
    ∀ j ∈ (events A (A i)).erase (.inl i), x j = false := by simp [selected]

theorem independent (x : State V E) : Matching A w (selected A w x) := by
  refine ⟨fun _ hi => (selected_iff.mp hi).1,?_⟩
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro v hv hu
  have he := (selected_iff.mp hi).2.2 (.inl j)
    (mem_erase.mpr ⟨by simpa using hne.symm,hits.mpr ⟨v,hv,hu⟩⟩)
  rw [(selected_iff.mp hj).2.1] at he
  contradiction

namespace Packing
variable [Fintype V] (h : Packing A w b δ)
include h
theorem supported (hb : 1 ≤ b) {x : State V E} {j : E} (hj : 0 < trimmed A w b t x j) :
    0 < w j ∧ ∀ i ∈ selected A w x, Disjoint (A i) (A j) ∧ i ≠ j := by
  have hr := hj.trans_le (trim_le (A:=A) (h.raw_nonneg t x) j)
  have hp := hr.trans_le (h.raw_le t x j)
  refine ⟨pos_of_mul_pos_right hp (factor_pos b t).le,?_⟩
  intro i hi
  have e : ∀ z ∈ events A (A j), x z = false := by
    by_contra he
    rw [raw,live,clear,ite_eq_right he,mul_zero,mul_zero] at hr
    exact lt_irrefl _ hr
  have ha := (selected_iff.mp hi).2.1
  have hd : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro v hv hu
    have he := e _ (hits.mpr ⟨v,hu,hv⟩)
    rw [ha] at he
    contradiction
  refine ⟨hd,?_⟩
  intro he
  subst j
  obtain ⟨v,hv⟩ := card_pos.mp (hb.trans_eq (h.size i).symm : 1 ≤ (A i).card)
  exact disjoint_left.mp hd hv hv

theorem join (hb : 1 ≤ b) {x : State V E} {M : Finset E}
    (hM : Matching A (trimmed A w b t x) M) :
    Matching A w (selected A w x ∪ M) ∧
    (selected A w x ∪ M).card = (selected A w x).card + M.card := by
  have hr (j) (hj : j ∈ M) := h.supported hb (hM.1 j hj)
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (selected_iff.mp hi).1
    exact (hr i hi).1
  · intro i hi j hj hne
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (independent x).2 i hi j hj hne
    · exact ((hr j hj).2 i hi).1
    · exact ((hr i hi).2 j hj).1.symm
    exact hM.2 i hi j hj hne
  · intro i hi hj
    exact ((hr i hj).2 i hi).2 rfl

end Packing
#print axioms Packing.join
end
end Nibble
