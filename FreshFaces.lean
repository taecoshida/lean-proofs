module
public import FreshEdges
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}
def bridgeFace (i : Fin k) : Fin 5 → Face (Nodes k h)
  | 0 => (C i.castSucc,Dt i.castSucc,C i.succ)
  | 1 => (C i.castSucc,Dt i.castSucc,Dt i.succ)
  | 2 => (C i.succ,Dt i.castSucc,aux i.castSucc)
  | 3 => (aux i.castSucc,C i.castSucc,Dt i.succ)
  | 4 => (C i.succ,aux i.castSucc,Dt i.succ)

def faces (x : D k → Bool) (cut : Bool) : Rows k h → Face (Nodes k h)
  | .inl (i,j) => cell (x i) i j
  | .inr (.inl (i,j)) => bridgeFace i j
  | .inr (.inr (.inl (i,false))) => (Q,C i,Zt i)
  | .inr (.inr (.inl (i,true))) => (Q,Zt i,nextD i)
  | .inr (.inr (.inr (.inl i))) => (Q,nextD i.castSucc,aux i.succ)
  | .inr (.inr (.inr (.inr (.inl i)))) => Fin.addCases (motive:=fun _ => Face (Nodes k h))
      (fun j => (Q,aux j,C j)) (fun j => (Q,lastV j.succ,lastV j.castSucc)) i
  | .inr (.inr (.inr (.inr (.inr false)))) => (O,Q,aux 0)
  | .inr (.inr (.inr (.inr (.inr true)))) =>
    if cut then (O,C 0,Dt 0) else (Q,nextD (Fin.last k),lastV (Fin.last h))

theorem same (x : D k → Bool) (u : Rows k h) (hu : u ≠ lock) :
    faces x false u = faces x true u := by
  rcases u with ⟨i,j⟩|⟨i,j⟩|⟨i,r⟩|i|i|r
  · rfl
  · rfl
  · cases r <;> rfl
  · rfl
  · rfl
  cases r
  · rfl
  exact (hu rfl).elim

variable {H : Type} [AddCommGroup H] (f : Potential (Nodes k h) H O)
theorem double_val (hs : (board k h).sparse f) (i : Fin k)
    (hg : ∀ j, eval f (bridgeFace i j) = 0) :
    value f i.succ = value f i.castSucc + value f i.castSucc ∧
    (value f i.castSucc = 0 → ∀ j, f.val (stepE i j).1 (stepE i j).2 = 0) := by
  have cc : f.val (C i.castSucc) (C i.succ) = 0 := zero f hs (fun h => h)
  have dd : f.val (Dt i.castSucc) (Dt i.succ) = 0 := zero f hs (fun h => h)
  obtain ⟨cw,dw,_⟩ := free f hs i.castSucc
  have e₀ := sub_eq_zero.mp (hg 0)
  have e₁ := sub_eq_zero.mp (hg 1)
  have e₂ := sub_eq_zero.mp (hg 2)
  have e₃ := sub_eq_zero.mp (hg 3)
  have e₄ := sub_eq_zero.mp (hg 4)
  simp only [bridgeFace,cc,dd,dw,add_zero] at e₀ e₁ e₂ e₃ e₄
  rw [f.flip (Dt i.castSucc) (C i.succ),← sub_eq_add_neg,sub_eq_zero] at e₀
  rw [f.flip (aux i.castSucc) (C i.castSucc),cw,neg_zero,zero_add] at e₃
  rw [← e₀] at e₂
  rw [← e₁] at e₃
  constructor
  · unfold value
    rw [← e₄,← e₂,← e₃]
  intro hx j
  unfold value at hx
  have e₅ : f.val (Dt i.succ) (aux i.castSucc) = 0 := by rw [f.flip,← e₃,hx,neg_zero]
  fin_cases j <;> simp [stepE,← e₀,← e₁,← e₂,e₅,hx]


end OB.Rim.Long
end
#print axioms OB.Rim.Long.double_val
