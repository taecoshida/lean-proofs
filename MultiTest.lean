module
public import MultiSeal
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Edges
variable {V E F I : Type} [LinearOrder V] {o : V} [DecidableEq I]
variable (B : Edges E o) [Fintype F] [DecidableEq F]
variable (w b : F → Face V) (t : I ↪ F) (d : I → ℕ)

structure Sufficient : Prop where
  same : ∀ u, (∀ i, t i ≠ u) → w u = b u
  vanish : ∀ (H : Type) [AddCommGroup H] (g : Potential V H o),
    B.sparse g → (∀ i, eval g (b i) = 0) → ∀ x y, g.val x y = 0
  amount : ∀ i (g : Potential V ℤ o), B.sparse g → (∀ u, eval g (b u) = unit (t i) u) →
    ∀ j, eval g (w (t j)) = if i = j then (d i : ℤ) else 0
  cover : ∀ v : V, ∀ i, ∃ u, v ∈ vertices (w u) ∧ (∀ j, t j ≠ u) ∧
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ g : Potential V ℤ o, B.sparse g →
      (∀ r, eval g (b r) = unit u r) → ∀ j, eval g (w (t j)) = if i = j then s else 0

variable [Fintype V]
def certifyMany (h : B.Sufficient w b t d) (e : F ≃ E) : MultiSeal (B.fill w) d where
  cut := B.fill b
  lock := ⟨fun i => .inl (t i),fun _ _ he => t.injective (Sum.inl.inj he)⟩
  same := by
    rintro (u|p) hi
    · exact h.same u (fun i he => hi i (congrArg _ he))
    rfl
  bij := solve o _ (B.bij e) fun H _ g hg =>
    h.vanish H g (B.restrict g (w:=b) fun p => hg (.inr p)) (fun i => hg (.inl i))
  gain := by
    intro i L hl j
    obtain ⟨hs,he⟩ := B.read_row b (t i) L hl
    have hd := h.amount i _ hs he j
    rw [evaluate] at hd
    exact hd
  read := by
    intro v i
    obtain ⟨u,hu,hn,s,hs,hg⟩ := h.cover v i
    refine ⟨.inl u,hu,fun j eq => hn j (Sum.inl.inj eq),s,hs,fun L hl j => ?_⟩
    obtain ⟨hp,hf⟩ := B.read_row b u L hl
    have hh := hg _ hp hf j
    rw [evaluate] at hh
    exact hh
end OB.Rim.Edges
end
#print axioms OB.Rim.Edges.certifyMany
