module
public import Retained
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim
variable {V E F A : Type} [LinearOrder V] {o : V}

namespace Edges
variable (B : Edges E o) [Fintype F] [DecidableEq F]
variable (w b : F → Face V) (t : F) (m : ℕ)

structure Checked : Prop where
  same : ∀ i, i ≠ t → w i = b i
  vanish : ∀ (H : Type) [AddCommGroup H] (g : Potential V H o),
    B.sparse g → (∀ i, eval g (b i) = 0) → ∀ x y, g.val x y = 0
  amount : ∀ g : Potential V ℤ o, B.sparse g → (∀ i, eval g (b i) = unit t i) →
    eval g (w t) = m
  cover : ∀ v : V, ∃ u, v ∈ vertices (w u) ∧ (u = t ∨
    (u ≠ t ∧ ∀ g : Potential V ℤ o, B.sparse g → (∀ i, eval g (b i) = unit u i) →
      eval g (w t) = 1 ∨ eval g (w t) = -1))

variable [Fintype V]

omit [Fintype F] in
theorem read_row (u : F) (L : Z V →ₗ[ℤ] ℤ)
    (h : ∀ i, L (vec (B.fill b i)) = unit (.inl u) i) :
    B.sparse (potential o L) ∧ ∀ i, eval (potential o L) (b i) = unit u i := by
  refine ⟨B.restrict _ (w:=b) (fun e => ?_),fun i => ?_⟩
  · rw [evaluate,h]; simp [unit]
  rw [evaluate]
  simpa [unit,fill] using h (.inl i)

def certify (h : B.Checked w b t m) (e : F ≃ E) : Seal (B.fill w) m where
  cut := B.fill b
  lock := .inl t
  same := by
    rintro (i|p) hi
    · exact h.same i (fun he => hi (congrArg _ he))
    rfl
  bij := solve o _ (B.bij e) fun H _ g hg =>
    h.vanish H g (B.restrict g (w:=b) fun p => hg (.inr p)) (fun i => hg (.inl i))
  gain := by
    intro L hl
    obtain ⟨hs,he⟩ := B.read_row b t L hl
    have hd := h.amount _ hs he
    rw [evaluate] at hd
    exact hd
  read := by
    intro v
    obtain ⟨u,hu,he⟩ := h.cover v
    refine ⟨.inl u,hu,?_⟩
    rcases he with he|⟨hn,hg⟩
    · exact Or.inl (congrArg _ he)
    refine Or.inr ⟨fun eq => hn (Sum.inl.inj eq),fun L hl => ?_⟩
    obtain ⟨hs,hf⟩ := B.read_row b u L hl
    have hh := hg _ hs hf
    rw [evaluate] at hh
    exact hh

/-- Extend a permutation of vertices to unused chords. -/
theorem complement_perm (p : Equiv.Perm V) (hp : p o = o)
    (hl : ∀ x y, B.live (p x) (p y) → B.live x y) :
    ∃ σ : Equiv.Perm B.Dead, ∀ u, touches (σ u).val.val (p u.val.val.1) (p u.val.val.2) := by
  have hs (u : B.Dead) := u.val.property
  have hx (u : B.Dead) : p u.val.val.1 ≠ p u.val.val.2 ∧
      p u.val.val.1 ≠ o ∧ p u.val.val.2 ≠ o :=
    ⟨p.injective.ne (hs u).1.ne,fun h => (hs u).2.1 (p.injective (h.trans hp.symm)),
      fun h => (hs u).2.2 (p.injective (h.trans hp.symm))⟩
  let f : B.Dead → B.Dead := fun u => ⟨sort _ _ (hx u),by
    intro h
    apply u.property
    apply hl
    rcases ordered _ _ (hx u) with ⟨a,b'⟩|⟨a,b'⟩
    · rwa [a,b'] at h
    apply B.live_flip.mpr
    rwa [a,b'] at h⟩
  have hi : Function.Injective f := by
    intro u v h
    have h₁ := ordered _ _ (hx u)
    have h₂ := ordered _ _ (hx v)
    change touches (f u).val.val _ _ at h₁
    rw [h] at h₁
    refine Subtype.ext (oriented (x:=u.val.val.1) (y:=u.val.val.2) (Or.inl ⟨rfl,rfl⟩) ?_)
    rcases h₁ with ⟨a,c⟩|⟨a,c⟩ <;> rcases h₂ with ⟨b',d⟩|⟨b',d⟩
    · exact Or.inl ⟨p.injective (b'.symm.trans a),p.injective (d.symm.trans c)⟩
    · exact Or.inr ⟨p.injective (d.symm.trans c),p.injective (b'.symm.trans a)⟩
    · exact Or.inr ⟨p.injective (b'.symm.trans a),p.injective (d.symm.trans c)⟩
    exact Or.inl ⟨p.injective (d.symm.trans c),p.injective (b'.symm.trans a)⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun u => ordered _ _ (hx u)⟩

end Edges
end OB.Rim
end
#print axioms OB.Rim.Edges.certify
#print axioms OB.Rim.Edges.complement_perm
