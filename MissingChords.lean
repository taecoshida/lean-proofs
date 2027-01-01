module
public import ShortChords
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

def permit : V k h → V k h → Prop
  | .inl (.inr (.inl _)), .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr (.inr (.inl _)))), .inl (.inr (.inr (.inr (.inl _)))) => False
  | .inl (.inr (.inl i)), .inl (.inr (.inr (.inr (.inl j)))) =>
    i = j ∨ Sites.rot hk 1 i = j ∨ Sites.rot hk 1 j = i
  | .inl (.inr (.inr (.inr (.inl i)))), .inl (.inr (.inl j)) =>
    i = j ∨ Sites.rot hk 1 i = j ∨ Sites.rot hk 1 j = i
  | .inl (.inr (.inl i)), .inl (.inr (.inr (.inl j)))
  | .inl (.inr (.inr (.inr (.inl i)))), .inl (.inr (.inr (.inl j)))
  | .inl (.inr (.inr (.inl j))), .inl (.inr (.inl i))
  | .inl (.inr (.inr (.inl j))), .inl (.inr (.inr (.inr (.inl i)))) =>
    i = j ∨ i = Sites.rot hk 2 j
  | .inl (.inr (.inr (.inr (.inr _)))), .inl (.inr _)
  | .inl (.inr _), .inl (.inr (.inr (.inr (.inr _)))) => False
  | _, _ => True

theorem allowed (e : E k h) :
    permit hk (ends hk e).1 (ends hk e).2 ∧ permit hk (ends hk e).2 (ends hk e).1 := by
  rcases e with ⟨i,j⟩|⟨i,j⟩|p
  · fin_cases j <;> simp [ends,de,pub,C,Dt,Zt,A,B,permit]
  · fin_cases j <;> simp [ends,be,pub,C,Dt,Zt,W,permit,move_one hk,offset₂ hk]
  simp [ends,pub,Q,permit]

variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O)
    (hs : (net hk).sparse f)
include hs

theorem missing {x y} (hxy : ¬permit hk x y) : f.val x y = 0 := by
  apply hs
  rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hxy (allowed hk e).1
  exact hxy (allowed hk e).2

theorem empty_bridge (i : Fin k) :
    f.val (C i.castSucc) (C i.succ) = 0 ∧ f.val (Dt i.castSucc) (Dt i.succ) = 0 ∧
    f.val (C i.castSucc) (W hk i) = 0 ∧ f.val (Dt i.castSucc) (W hk i) = 0 := by
  have hh : ¬(i.castSucc = back hk i ∨ i.castSucc = Sites.rot hk 2 (back hk i)) := by
    rw [offset₂ hk]
    exact not_or.mpr ⟨Ne.symm (prior hk i).1,fun e => by have := congrArg Fin.val e; simp at this⟩
  exact ⟨missing hk f hs (fun h => h),missing hk f hs (fun h => h),
    missing hk f hs hh,missing hk f hs hh⟩

theorem outgoing (i : D k) : f.val (Zt i) (far hk i) = 0 := by
  have hi : Sites.rot hk 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact missing hk f hs (not_or.mpr
    ⟨(zd hk i 0 (by decide)) ∘ (fun e => e.trans hi.symm),zd hk i 2 (by decide)⟩)

theorem incoming (i : D k) : f.val (far hk i) (C (Sites.rot hk 1 i)) = 0 := by
  obtain ⟨a,b,c⟩ := dc hk i
  exact missing hk f hs (not_or.mpr ⟨a,not_or.mpr ⟨c,Ne.symm b⟩⟩)

theorem blank (i : Fin h) (p : Place k h) : f.val (pad i) (pub p) = 0 := by
  apply missing hk f hs
  rcases p with _|_|_|_ <;> exact fun h => h

theorem blank_end (i : Fin h) :
    f.val (endpt i.succ) (endpt i.castSucc) = 0 := by
  have h₁ (j : Fin (h+1)) : f.val (pad i) (endpt j) = 0 := by
    cases j using Fin.cases with
    | zero => exact blank hk f hs i _
    | succ j => simpa [endpt] using blank hk f hs i (.inr (.inr (.inr j)))
  simpa only [endpt,Fin.cases_succ] using h₁ i.castSucc

theorem finish : f.val (far hk (Fin.last k)) (endpt (Fin.last h)) = 0 := by
  have hh : Sites.rot hk 1 (Fin.last k) = 0 := by
    apply Fin.ext
    change (k+1)%(k+1) = 0
    exact Nat.mod_self _
  have go (i : Fin (h+1)) : f.val (far hk (Fin.last k)) (endpt i) = 0 := by
    cases i using Fin.cases with
    | zero =>
      have hh' := incoming hk f hs (Fin.last k)
      rw [hh] at hh'
      exact hh'
    | succ i =>
      rw [f.flip,endpt,Fin.cases_succ,far,Dt,blank hk f hs,neg_zero]
  exact go _

end OB.Rim.Short
end
#print axioms OB.Rim.Short.finish
#print axioms OB.Rim.Short.empty_bridge
