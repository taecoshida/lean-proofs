module
public import CochainCut
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim
variable {V E F A : Type} [LinearOrder V] {o : V}

def touches (p : V × V) (u v : V) := (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)

structure Edges (E : Type) (o : V) where
  ends : E → V × V
  sound : ∀ i, (ends i).1 ≠ (ends i).2 ∧ (ends i).1 ≠ o ∧ (ends i).2 ≠ o
  inj : Function.Injective ends
  noflip : ∀ i j, ends i ≠ (ends j).swap

namespace Edges
variable (B : Edges E o)
def live (u v : V) := ∃ i, touches (B.ends i) u v

def sort (x y : V) (h : x ≠ y ∧ x ≠ o ∧ y ≠ o) : Star.Chord o :=
  if he : x < y then ⟨(x,y),he,h.2⟩
  else ⟨(y,x),lt_of_le_of_ne (le_of_not_gt he) (Ne.symm h.1),h.2.2,h.2.1⟩

omit [LinearOrder V] in
theorem symmetric {u v : V} (p : V × V) : touches p u v ↔ touches p v u := or_comm

theorem ordered (x y : V) (h : x ≠ y ∧ x ≠ o ∧ y ≠ o) :
    touches (sort x y h).val x y := by
  unfold sort
  split
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨rfl,rfl⟩

theorem oriented {p q : Star.Chord o} {x y : V} (hp : touches p.val x y)
    (hq : touches q.val x y) : p = q := by
  apply Subtype.ext
  have a := p.property.1
  have b := q.property.1
  rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hq with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    rw [h₁,h₂] at a <;> rw [h₃,h₄] at b
  · exact Prod.ext (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  · exact False.elim (lt_asymm a b)
  · exact False.elim (lt_asymm a b)
  · exact Prod.ext (h₁.trans h₃.symm) (h₂.trans h₄.symm)

omit [LinearOrder V] in
theorem live_flip {x y : V} : B.live x y ↔ B.live y x :=
  exists_congr fun _ => symmetric _

abbrev Kept := {p : Star.Chord o // B.live p.val.1 p.val.2}
abbrev Dead := {p : Star.Chord o // ¬B.live p.val.1 p.val.2}
abbrev Index (F : Type) := F ⊕ B.Dead

def key (i : E) : B.Kept :=
  ⟨sort _ _ (B.sound i),i,by
    have h := ordered _ _ (B.sound i)
    rcases h with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨h.symm,k.symm⟩
    exact Or.inr ⟨k.symm,h.symm⟩⟩

def keys : E ≃ B.Kept := Equiv.ofBijective B.key (by
  constructor
  · intro i j h
    have hi := ordered _ _ (B.sound i)
    have hj := ordered _ _ (B.sound j)
    change touches (B.key i).val.val _ _ at hi
    change touches (B.key j).val.val _ _ at hj
    rw [h] at hi
    rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases hj with ⟨c,d⟩|⟨c,d⟩
    · exact B.inj (Prod.ext (a.symm.trans c) (b.symm.trans d))
    · exact False.elim (B.noflip i j (Prod.ext (a.symm.trans c) (b.symm.trans d)))
    · exact False.elim (B.noflip i j (Prod.ext (b.symm.trans d) (a.symm.trans c)))
    exact B.inj (Prod.ext (b.symm.trans d) (a.symm.trans c))
  intro p
  obtain ⟨i,hi⟩ := p.property
  refine ⟨i,Subtype.ext (oriented (ordered _ _ (B.sound i)) ?_)⟩
  rcases hi with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a.symm,b.symm⟩
  exact Or.inr ⟨b.symm,a.symm⟩)

def bij (e : F ≃ E) : B.Index F ≃ Star.Chord o :=
  (Equiv.sumCongr (e.trans B.keys) (Equiv.refl _)).trans
    (Equiv.sumCompl fun p : Star.Chord o => B.live p.val.1 p.val.2)

def fill (w : F → Face V) : B.Index F → Face V
  | .inl t => w t
  | .inr e => (o,e.val.val.1,e.val.val.2)

variable [AddCommGroup A] (f : Potential V A o)

def sparse := ∀ x y, ¬B.live x y → f.val x y = 0

theorem restrict {w : F → Face V}
    (h : ∀ e : B.Dead, eval f (B.fill w (.inr e)) = 0) : B.sparse f := by
  have hh (x y : V) (he : x < y) (hx : x ≠ o) (hy : y ≠ o) (hl : ¬B.live x y) :
      f.val x y = 0 := (eval_root f x y).symm.trans (h ⟨⟨(x,y),he,hx,hy⟩,hl⟩)
  intro x y hl
  by_cases hx : x = o
  · subst x; exact f.ground y
  by_cases hy : y = o
  · subst y; rw [f.flip,f.ground,neg_zero]
  rcases lt_trichotomy x y with he|rfl|he
  · exact hh _ _ he hx hy hl
  · exact f.diag _
  rw [f.flip,hh _ _ he hy hx (mt (B.live_flip.mpr) hl),neg_zero]

omit [LinearOrder V] in
theorem zero (hs : B.sparse f) (he : ∀ i, f.val (B.ends i).1 (B.ends i).2 = 0)
    (x y : V) : f.val x y = 0 := by
  by_cases h : B.live x y
  · obtain ⟨i,⟨a,b⟩|⟨a,b⟩⟩ := h
    · rw [← a,← b]; exact he _
    rw [f.flip,← a,← b,he,neg_zero]
  exact hs _ _ h

end Edges
end OB.Rim
end
#print axioms OB.Rim.Edges.bij
#print axioms OB.Rim.Edges.restrict
