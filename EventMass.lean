module
public import Fractional
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {w : E → ℝ} {b : ℕ} {δ t : ℝ}

def cost (A : E → Finset V) (w : E → ℝ) (s : Finset V) :=
  ∑ j ∈ events A s, rate A w j

theorem events_union (A : E → Finset V) (s t : Finset V) :
    events A (s ∪ t) = events A s ∪ events A t := by
  ext j
  simp only [events,mem_biUnion,mem_union]
  grind

theorem hits {i : E} {s : Finset V} :
    Sum.inl i ∈ events A s ↔ ∃ v ∈ s, v ∈ A i := by simp [events]

@[simp] theorem single_cost (A : E → Finset V) (w : E → ℝ) (v : V) : cost A w {v} = 1 := by
  simpa only [cost,events,singleton_biUnion] using Packing.unit (A:=A) (w:=w) v

namespace Packing
variable (h : Packing A w b δ)
include h

theorem cost_pos (s : Finset V) : 0 ≤ cost A w s := sum_nonneg fun j _ => h.rate_nonneg j

theorem cross (s : Finset V) {u : V} (hu : u ∉ s) :
    ∑ j ∈ incident A u ∩ events A s, rate A w j ≤ s.card * δ := by
  unfold events
  rw [inter_biUnion]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [biUnion_insert,card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    have ha := h.overlap u v (by intro e; exact hu (by simp [e]))
    have hb := ih (fun hm => hu (mem_insert_of_mem hm))
    let X := incident A u ∩ incident A v
    let Y := s.biUnion fun z => incident A u ∩ incident A z
    have h₀ : 0 ≤ ∑ j ∈ X ∩ Y, rate A w j := sum_nonneg fun i _ => h.rate_nonneg i
    have eq := sum_union_inter (s₁:=X) (s₂:=Y) (f:=rate A w)
    unfold X Y at h₀ eq
    linarith

theorem bounds (s : Finset V) :
    s.card - (s.card:ℝ)^2*δ ≤ cost A w s ∧ cost A w s ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [cost,events]
  | @insert v s hv ih =>
    have eq := sum_union_inter (s₁:=incident A v) (s₂:=events A s) (f:=rate A w)
    rw [unit] at eq
    have h₁ := h.cross s hv
    have h₀ : 0 ≤ ∑ j ∈ incident A v ∩ events A s, rate A w j :=
      sum_nonneg fun i _ => h.rate_nonneg i
    have he : events A (insert v s) = incident A v ∪ events A s := biUnion_insert
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    unfold cost at *
    rw [he]
    have h₂ : 0 ≤ (s.card:ℝ)*δ := mul_nonneg (by positivity) h.pos
    constructor <;> linarith [h.pos]

end Packing
#print axioms Packing.bounds
end
end Nibble
