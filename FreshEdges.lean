module
public import FreshPlaces
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}

def allow : Nodes k h → Nodes k h → Prop
  | .inl (.inr (.inl _)), .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr (.inr (.inl _)))), .inl (.inr (.inr (.inr (.inl _)))) => False
  | .inl (.inr (.inr (.inl i))), .inl (.inr (.inr (.inr (.inl j))))
  | .inl (.inr (.inr (.inr (.inl i)))), .inl (.inr (.inr (.inl j))) => i = j
  | .inl (.inr (.inl i)), .inl (.inr (.inr (.inr (.inr j))))
  | .inl (.inr (.inr (.inr (.inl i)))), .inl (.inr (.inr (.inr (.inr j))))
  | .inl (.inr (.inr (.inr (.inr j)))), .inl (.inr (.inl i))
  | .inl (.inr (.inr (.inr (.inr j)))), .inl (.inr (.inr (.inr (.inl i)))) => i.val = j.val+1
  | .inl (.inr (.inr (.inr (.inr _)))), .inl (.inr (.inr (.inr (.inr _)))) => False
  | _, _ => True

theorem ok (e : Keys k h) :
    allow (endpoints e).1 (endpoints e).2 ∧ allow (endpoints e).2 (endpoints e).1 := by
  rcases e with ⟨i,t⟩|⟨i,t⟩|p
  · fin_cases t <;> simp [endpoints,de,A,B,C,Dt,Zt,pub,allow]
  · fin_cases t <;> simp [endpoints,stepE,C,Dt,aux,Short.pad,pub,allow]
  simp [endpoints,Q,pub,allow]

variable {H : Type} [AddCommGroup H] (f : Potential (Nodes k h) H O)
    (hs : (board k h).sparse f)
include hs

theorem zero {x y} (hxy : ¬allow x y) : f.val x y = 0 := by
  apply hs
  rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hxy (ok e).1
  exact hxy (ok e).2

theorem free (i : D k) :
    f.val (C i) (aux i) = 0 ∧ f.val (Dt i) (aux i) = 0 ∧ f.val (aux i) (C i) = 0 := by
  have hh : i.val ≠ (Fin.castAdd h i).val + 1 := by simp
  exact ⟨zero f hs hh,zero f hs hh,zero f hs hh⟩

theorem depart (hk : 2 ≤ k+1) (i : D k) : f.val (Zt i) (nextD i) = 0 :=
  zero f hs (Ne.symm (changes hk i))

theorem enter (i : Fin k) : f.val (nextD i.castSucc) (aux i.succ) = 0 := by
  unfold nextD
  rw [rotate_next]
  exact (free f hs _).2.1

theorem path (i : Fin h) : f.val (lastV i.succ) (lastV i.castSucc) = 0 := by
  have hh (j : Fin (h+1)) : f.val (tailV i) (lastV j) = 0 := by
    cases j using Fin.cases with
    | zero => exact zero f hs (fun h => h)
    | succ j => rw [lastV,Fin.cases_succ]; exact zero f hs (fun h => h)
  rw [lastV,Fin.cases_succ]
  exact hh _

theorem last_step : f.val (nextD (Fin.last k)) (lastV (Fin.last h)) = 0 := by
  unfold nextD
  rw [finRotate_last]
  have hh (j : Fin (h+1)) : f.val (Dt 0) (lastV j) = 0 := by
    cases j using Fin.cases with
    | zero => exact (free f hs 0).2.1
    | succ j =>
      rw [lastV,Fin.cases_succ]
      exact zero f hs (show (0 : ℕ) ≠ (Fin.natAdd (k+1) j).val+1 by omega)
  exact hh _

end OB.Rim.Long
end
#print axioms OB.Rim.Long.last_step
