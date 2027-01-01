module
public import CyclicDeck
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}

abbrev Nodes (k h : ℕ) := Short.V k (k+1+h)
abbrev P (k h : ℕ) := Place k (k+1+h)
abbrev Keys (k h : ℕ) := E k (k+1+h)
abbrev Rows (k h : ℕ) := F k (k+1+h)

abbrev aux (i : D k) : Nodes k h := Short.pad (Fin.castAdd h i)
abbrev tailV (i : Fin h) : Nodes k h := Short.pad (Fin.natAdd (k+1) i)
def lastV (i : Fin (h+1)) : Nodes k h := Fin.cases (aux 0) tailV i
abbrev nextD (i : D k) : Nodes k h := Dt (finRotate (k+1) i)

def stepE (i : Fin k) : Fin 4 → Nodes k h × Nodes k h
  | 0 => (C i.succ,Dt i.castSucc)
  | 1 => (C i.castSucc,Dt i.succ)
  | 2 => (C i.succ,aux i.castSucc)
  | 3 => (Dt i.succ,aux i.castSucc)

def endpoints : Keys k h → Nodes k h × Nodes k h
  | .inl (i,j) => de i j
  | .inr (.inl (i,j)) => stepE i j
  | .inr (.inr p) => (Q,pub p)

theorem inc (e : Keys k h) : Short.order (endpoints e).1 < Short.order (endpoints e).2 := by
  rcases e with ⟨i,t⟩|⟨i,t⟩|p
  · fin_cases t <;> simp [endpoints,de,A,B,C,Dt,Zt,pub,Short.order]
  · fin_cases t <;> simp [endpoints,stepE,C,Dt,aux,Short.pad,pub,Short.order]
  rcases p with _|_|_|_ <;> simp [endpoints,Q,pub,Short.order]

theorem valid (e : Keys k h) :
    (endpoints e).1 ≠ (endpoints e).2 ∧ (endpoints e).1 ≠ O ∧ (endpoints e).2 ≠ O := by
  refine ⟨fun eq => (inc e).ne (congrArg Short.order eq),?_⟩
  rcases e with ⟨i,t⟩|⟨i,t⟩|p
  · fin_cases t <;> simp [endpoints,de,A,B,C,Dt,Zt,pub,O]
  · fin_cases t <;> simp [endpoints,stepE,C,Dt,aux,Short.pad,pub,O]
  simp [endpoints,Q,O,pub]

set_option maxHeartbeats 2000000 in
theorem distinct : Function.Injective (endpoints (k:=k) (h:=h)) := by
  rintro (⟨i,t⟩|⟨i,t⟩|p) (⟨j,u⟩|⟨j,u⟩|q) he
  · fin_cases t <;> fin_cases u <;> simp [endpoints,de,A,B,C,Dt,Zt,pub] at he ⊢ <;> exact he
  · fin_cases t <;> fin_cases u <;>
      simp [endpoints,de,stepE,A,B,C,Dt,Zt,aux,Short.pad,pub] at he
    all_goals obtain ⟨rfl,e⟩ := he; have := congrArg Fin.val e; simp at this
  · fin_cases t <;> simp [endpoints,de,A,B,C,Dt,Zt,pub,Q] at he
  · fin_cases t <;> fin_cases u <;>
      simp [endpoints,de,stepE,A,B,C,Dt,Zt,aux,Short.pad,pub] at he
    all_goals obtain ⟨rfl,e⟩ := he; have := congrArg Fin.val e; simp at this
  · fin_cases t <;> fin_cases u <;>
      simp [endpoints,stepE,C,Dt,aux,Short.pad,pub] at he ⊢
    all_goals first | exact he | (simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at he; omega)
  · fin_cases t <;> simp [endpoints,stepE,C,Dt,aux,Short.pad,pub,Q] at he
  · fin_cases u <;> simp [endpoints,de,A,B,C,Dt,Zt,pub,Q] at he
  · fin_cases u <;> simp [endpoints,stepE,C,Dt,aux,Short.pad,pub,Q] at he
  simpa [endpoints,pub] using he

def board (k h : ℕ) : Edges (Keys k h) (O : Nodes k h) where
  ends := endpoints
  sound := valid
  inj := distinct
  noflip i j eq := by
    have u := inc i
    rw [eq] at u
    exact (inc j).not_ge u.le

theorem rotate_next (i : Fin k) : finRotate (k+1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add_one,ite_eq_right (show i.castSucc ≠ Fin.last k by intro e;have := congrArg Fin.val e; simp at this;omega)]
  rfl

theorem changes (hk : 2 ≤ k+1) (i : D k) : finRotate (k+1) i ≠ i := by
  intro he
  have := congrArg Fin.val he
  rw [finRotate_apply,Fin.val_add_one] at this
  split at this
  next h => subst i; simp at this; omega
  omega

end OB.Rim.Long
end
#print axioms OB.Rim.Long.board
