module
public import PoissonMarks
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

def star (A : E → Finset V) (v : V) := univ.filter (fun i => v ∈ A i)
def load (A : E → Finset V) (w : E → ℝ) (v : V) := ∑ i ∈ star A v, w i

structure Packing (A : E → Finset V) (w : E → ℝ) (b : ℕ) (δ : ℝ) : Prop where
  size : ∀ i, (A i).card = b
  nonneg : ∀ i, 0 ≤ w i
  capacity : ∀ v, load A w v ≤ 1
  pair : ∀ u v, u ≠ v → ∑ i ∈ star A u ∩ star A v, w i ≤ δ
  pos : 0 ≤ δ

omit [DecidableEq E] in
@[simp] theorem star_mem {v : V} {i : E} : i ∈ star A v ↔ v ∈ A i := by simp [star]

def incident (A : E → Finset V) (v : V) : Finset (E ⊕ V) :=
  insert (.inr v) ((star A v).map (Function.Embedding.inl))
def events (A : E → Finset V) (s : Finset V) := s.biUnion (incident A)
def rate (A : E → Finset V) (w : E → ℝ) : E ⊕ V → ℝ :=
  Sum.elim w (fun v => 1 - load A w v)

@[simp] theorem active {v : V} {i : E} : Sum.inl i ∈ incident A v ↔ v ∈ A i := by
  simp [incident]
@[simp] theorem ghost {v u : V} : Sum.inr u ∈ incident A v ↔ u = v := by
  simp [incident]

omit [DecidableEq E] in
theorem swap_sum [Fintype V] (f : V → E → ℝ) :
    (∑ v, ∑ i ∈ star A v, f v i) = ∑ i, ∑ v ∈ A i, f v i := by
  simp only [star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

namespace Packing
variable (h : Packing A w b δ)
include h

theorem load_nonneg (v : V) : 0 ≤ load A w v := sum_nonneg fun i _ => h.nonneg i

theorem mass_le [Fintype V] (hb : 1 ≤ b) : ∑ i, w i ≤ Fintype.card V := by
  have h' := sum_le_sum (s:=univ) (fun v _ => h.capacity v)
  unfold load at h'
  rw [swap_sum (A:=A) (fun _ i => w i)] at h'
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one,h.size,← mul_sum] at h'
  exact (le_mul_of_one_le_left (sum_nonneg fun i _ => h.nonneg i)
    (show (1:ℝ) ≤ b by exact_mod_cast hb)).trans h'

theorem rate_nonneg (j : E ⊕ V) : 0 ≤ rate A w j := by
  cases j with
  | inl i => exact h.nonneg _
  | inr v => exact sub_nonneg.mpr (h.capacity v)

omit h in
theorem unit (v : V) : ∑ j ∈ incident A v, rate A w j = 1 := by
  unfold incident
  rw [sum_insert (by simp),sum_map]
  change (1 - load A w v) + load A w v = 1
  abel

theorem overlap (u v : V) (hne : u ≠ v) :
    ∑ j ∈ incident A u ∩ incident A v, rate A w j ≤ δ := by
  have e : incident A u ∩ incident A v =
      (star A u ∩ star A v).map (Function.Embedding.inl : E ↪ E ⊕ V) := by
    ext j; cases j <;> simp; grind
  rw [e,sum_map]
  exact h.pair u v hne

end Packing
end
end Nibble
