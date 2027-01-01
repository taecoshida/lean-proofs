module
public import JointDigits
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

abbrev first (j : I) : Slots k h := .inr (.inl j)
abbrev line (j : I) : Chain (Slots k h) (first j) := path (first j)
def exitV (j : I) (s : Slots k h) : V k h :=
  match (line j).next s with
  | some p => sep p
  | none => Hub j

def digitStep (j : I) (t : D k) : Fin 7 → V k h × V k h
  | 0 => (sep (.inl t),if t.1 = j then C t else L t j)
  | 1 => if t.1 = j then (C t,Zt t) else (L t j,C t)
  | 2 => if t.1 = j then (Zt t,L t j) else (C t,R t j)
  | 3 => if t.1 = j then (L t j,R t j) else (R t j,Zt t)
  | 4 => (if t.1 = j then R t j else Zt t,W t)
  | 5 => (W t,Dt t)
  | 6 => (Dt t,exitV j (.inl t))

def sideStep (j i : I) : Fin 3 → V k h × V k h
  | 0 => (sep (.inr (.inl i)),left i)
  | 1 => (left i,right i j)
  | 2 => (right i j,exitV j (.inr (.inl i)))

def walk (j : I) : Route k h → V k h × V k h
  | .inl (t,r) => digitStep j t r
  | .inr (.inl (i,r)) => sideStep j i r
  | .inr (.inr a) => (sep (.inr (.inr a)),exitV j (.inr (.inr a)))

def fanFace (j i : I) : Face (V k h) :=
  match (path j).next i with
  | some l => (Q i,Hub j,Q l)
  | none => (O,Q i,Hub j)

def form (x : D k → Bool) (cut : Bool) : F k h → Face (V k h)
  | .inl (i,r) => cell (x i) i r
  | .inr (.inl (i,r)) => bridgeFace i r
  | .inr (.inr (.inl (i,r))) => outlet i r
  | .inr (.inr (.inr (.inl (j,i)))) => (left i,Hub i,right i j)
  | .inr (.inr (.inr (.inr (.inl (j,i))))) => fanFace j i
  | .inr (.inr (.inr (.inr (.inr (.inl (j,t)))))) => (Q j,walk j t)
  | .inr (.inr (.inr (.inr (.inr (.inr j))))) =>
    if cut then (O,C (init k j),Dt (init k j)) else (O,sep (first j),Q j)

theorem same (x : D k → Bool) (u : F k h) (hu : ∀ j, lock j ≠ u) :
    form x false u = form x true u := by
  rcases u with _|_|_|_|_|_|j <;> first | rfl | exact (hu j rfl).elim

theorem visited (j : I) (p : P k h) : ∃ t : Route k h, (walk j t).1 = pub p := by
  rcases p with i|i|i|i|⟨a,b⟩|⟨i,b⟩|p
  · by_cases e : i.1 = j
    · exact ⟨.inl (i,1),by simp [walk,digitStep,e,C]⟩
    exact ⟨.inl (i,2),by simp [walk,digitStep,e,C]⟩
  · exact ⟨.inl (i,6),rfl⟩
  · by_cases e : i.1 = j
    · exact ⟨.inl (i,2),by simp [walk,digitStep,e,Zt]⟩
    exact ⟨.inl (i,4),by simp [walk,digitStep,e,Zt]⟩
  · exact ⟨.inl (i,5),rfl⟩
  · obtain ⟨i,rfl⟩ := ((dx k).col j).surjective a
    cases b <;> by_cases e : i.1 = j
    · exact ⟨.inl (i,3),by simp [walk,digitStep,e,L,U,aux]⟩
    · exact ⟨.inl (i,1),by simp [walk,digitStep,e,L,U,aux]⟩
    · exact ⟨.inl (i,4),by simp [walk,digitStep,e,R,U,aux]⟩
    exact ⟨.inl (i,3),by simp [walk,digitStep,e,R,U,aux]⟩
  · cases b
    · exact ⟨.inr (.inl (i,1)),rfl⟩
    obtain ⟨a,rfl⟩ := ((ix I).col j).surjective i
    exact ⟨.inr (.inl (a,2)),rfl⟩
  rcases p with t|i|a
  · exact ⟨.inl (t,0),rfl⟩
  · exact ⟨.inr (.inl (i,0)),rfl⟩
  exact ⟨.inr (.inr a),rfl⟩
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.visited
