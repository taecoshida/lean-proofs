module
public import ShortPositions
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

theorem sound (u : E k h) : (ends hk u).1 ≠ (ends hk u).2 ∧
    (ends hk u).1 ≠ O ∧ (ends hk u).2 ≠ O := by
  rcases u with ⟨i,t⟩|⟨i,t⟩|p
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,O]
  · fin_cases t <;> simp [ends,be,C,Dt,W,Zt,pub,O]
  simp [ends,Q,O,pub]

set_option maxHeartbeats 2000000 in
theorem different : Function.Injective (ends hk (h:=h)) := by
  rintro (⟨i,t⟩|⟨i,t⟩|p) (⟨j,u⟩|⟨j,u⟩|q) he
  · fin_cases t <;> fin_cases u <;> simp [ends,de,A,B,C,Dt,Zt,pub] at he ⊢ <;> exact he
  · fin_cases t <;> fin_cases u <;>
      simp [ends,de,be,A,B,C,Dt,Zt,W,pub] at he
    all_goals obtain ⟨rfl,e⟩ := he
    all_goals first | exact False.elim ((prior hk _).2 e.symm) | (have hh := congrArg Fin.val e; simp at hh)
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,Q] at he
  · fin_cases t <;> fin_cases u <;>
      simp [ends,de,be,A,B,C,Dt,Zt,W,pub] at he
    all_goals obtain ⟨rfl,e⟩ := he
    all_goals first | exact False.elim ((prior hk _).2 e) | (have hh := congrArg Fin.val e; simp at hh)
  · fin_cases t <;> fin_cases u <;>
      simp [ends,be,C,Dt,Zt,W,pub] at he ⊢
    all_goals first | exact he | exact he.1 | (simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at he; omega)
  · fin_cases t <;> simp [ends,be,C,Dt,Zt,W,pub,Q] at he
  · fin_cases u <;> simp [ends,de,A,B,C,Dt,Zt,pub,Q] at he
  · fin_cases u <;> simp [ends,be,C,Dt,Zt,W,pub,Q] at he
  simpa [ends,pub] using he

def order : V k h → ℕ
  | .inr (_,false) => 1
  | .inr (_,true) => 2
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 3
  | .inl (.inr (.inr (.inr (.inl _)))) => 4
  | .inl (.inr _) => 5

theorem increasing (u : E k h) : order (ends hk u).1 < order (ends hk u).2 := by
  rcases u with ⟨i,t⟩|⟨i,t⟩|p
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,order]
  · fin_cases t <;> simp [ends,be,C,Dt,W,Zt,pub,order]
  rcases p with _|_|_|_ <;> simp [ends,Q,pub,order]

def net : Edges (E k h) (O : V k h) where
  ends := ends hk
  sound := sound hk
  inj := different hk
  noflip i j eq := by
    have u := increasing hk i
    rw [eq] at u
    exact (increasing hk j).not_ge u.le
end OB.Rim.Short
end
#print axioms OB.Rim.Short.net
