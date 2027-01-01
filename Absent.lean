module
public import JointEdges
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] {k : I → ℕ} {h : ℕ}

inductive Tag
  | center | hub | sep | a | c (v : ℕ) | d (v : ℕ) | z | w (v : ℕ) | read | endp

def label : V k h → Tag
  | .inr _ | .inl none => .a
  | .inl (some (.inl _)) => .center
  | .inl (some (.inr (.inl _))) => .hub
  | .inl (some (.inr (.inr p))) => match p with
    | .inl t => .c t.2.val
    | .inr (.inl t) => .d t.2.val
    | .inr (.inr (.inl _)) => .z
    | .inr (.inr (.inr (.inl t))) => .w t.2.val
    | .inr (.inr (.inr (.inr (.inl _)))) => .read
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .endp
    | .inr (.inr (.inr (.inr (.inr (.inr _))))) => .sep

def allowed : Tag → Tag → Prop
  | .center, .center => False
  | .center, _ | _, .center => True
  | .hub, _ | _, .hub | .sep, _ | _, .sep => False
  | .c _, .c _ | .d _, .d _ => False
  | .c i, .w j | .d i, .w j | .w j, .c i | .w j, .d i => i = j+1
  | .read, .read | .read, .z | .z, .read | .z, .w _ | .read, .w _ => False
  | _, _ => True

theorem ok (e : E k h) :
    allowed (label (ends e).1) (label (ends e).2) ∧
    allowed (label (ends e).2) (label (ends e).1) := by
  rcases e with ⟨i,t⟩|⟨u,t⟩|⟨x,t⟩|⟨j,i⟩|⟨j,i⟩|⟨j,p⟩
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,label,allowed]
  · fin_cases t <;> simp [ends,be,C,Dt,W,pub,label,allowed,hi,lo]
  · fin_cases t <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,label,allowed]
  · simp [ends,left,right,tip,pub,label,allowed]
  · simp [ends,Hub,Q,label,allowed]
  · rcases p with _|_|_|_|_|_|_ <;> simp [ends,Q,pub,label,allowed]

variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O) (hs : (board k h).sparse f)
include hs in
theorem zero {x y} (hxy : ¬allowed (label x) (label y)) : f.val x y = 0 := by
  apply hs
  rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hxy (ok e).1
  exact hxy (ok e).2

include hs in
theorem free (i : D k) :
    f.val (C i) (W i) = 0 ∧ f.val (Dt i) (W i) = 0 ∧ f.val (W i) (Dt i) = 0 := by
  have hh : i.2.val ≠ i.2.val + 1 := by omega
  exact ⟨zero f hs hh,zero f hs hh,zero f hs hh⟩
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.zero
