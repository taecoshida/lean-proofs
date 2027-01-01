module
public import SealTest
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

/-- k counts the bridges. There are k+1 digits. -/
abbrev D (k : ℕ) := Fin (k+1)
abbrev Place (k h : ℕ) := D k ⊕ (D k ⊕ (D k ⊕ Fin h))
abbrev Public (k h : ℕ) := Bool ⊕ Place k h
abbrev V (k h : ℕ) := Switch.Site (Public k h) (D k)
abbrev E (k h : ℕ) := (D k × Fin 10) ⊕ ((Fin k × Fin 4) ⊕ Place k h)
abbrev F (k h : ℕ) := (D k × Fin 9) ⊕ ((Fin k × Fin 5) ⊕
  ((D k × Bool) ⊕ (Fin k ⊕ (Fin h ⊕ Bool))))

abbrev O : V k h := .inl (.inl false)
abbrev Q : V k h := .inl (.inl true)
abbrev pub (u : Place k h) : V k h := .inl (.inr u)
abbrev C (i : D k) : V k h := pub (.inl i)
abbrev Zt (i : D k) : V k h := pub (.inr (.inl i))
abbrev Dt (i : D k) : V k h := pub (.inr (.inr (.inl i)))
abbrev pad (i : Fin h) : V k h := pub (.inr (.inr (.inr i)))
abbrev A (i : D k) : V k h := .inr (i,false)
abbrev B (i : D k) : V k h := .inr (i,true)

def back (i : Fin k) := (Sites.rot hk 1).symm i.castSucc
def W (i : Fin k) : V k h := Zt (back hk i)
def far (i : D k) : V k h := Dt (Sites.rot hk 3 i)
def endpt (i : Fin (h+1)) : V k h := Fin.cases (C 0) pad i
def lock : F k h := .inr (.inr (.inr (.inr (.inr true))))
def start : F k h := .inr (.inr (.inr (.inr (.inr false))))
def digit (i : D k) (j : Fin 9) : F k h := .inl (i,j)
def bridge (i : Fin k) (j : Fin 5) : F k h := .inr (.inl (i,j))
def read (i : D k) : F k h := .inr (.inr (.inl (i,false)))
def move (i : D k) : F k h := .inr (.inr (.inl (i,true)))
def link (i : Fin k) : F k h := .inr (.inr (.inr (.inl i)))
def extra (i : Fin h) : F k h := .inr (.inr (.inr (.inr (.inl i))))

def de (i : D k) : Fin 10 → V k h × V k h
  | 0 => (A i,B i)
  | 1 => (A i,C i)
  | 2 => (A i,Dt i)
  | 3 => (B i,C i)
  | 4 => (B i,Dt i)
  | 5 => (A i,Zt i)
  | 6 => (B i,Zt i)
  | 7 => (C i,Dt i)
  | 8 => (C i,Zt i)
  | 9 => (Dt i,Zt i)

def be (i : Fin k) : Fin 4 → V k h × V k h
  | 0 => (C i.succ,Dt i.castSucc)
  | 1 => (C i.castSucc,Dt i.succ)
  | 2 => (C i.succ,W hk i)
  | 3 => (Dt i.succ,W hk i)

def ends : E k h → V k h × V k h
  | .inl (i,j) => de i j
  | .inr (.inl (i,j)) => be hk i j
  | .inr (.inr p) => (Q,pub p)

theorem move_one (i : Fin k) : Sites.rot hk 1 i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.succ.isLt

theorem offset₁ (i : Fin k) : Sites.rot hk 1 (back hk i) = i.castSucc :=
  Equiv.apply_symm_apply _ _

theorem offset₂ (i : Fin k) : Sites.rot hk 2 (back hk i) = i.succ := by
  rw [← move_one hk i,← offset₁ hk i]
  apply Fin.ext
  change _ = ((_ % (k+1) + 1) % (k+1))
  rw [Nat.mod_add_mod]
  rfl

theorem prior (i : Fin k) : back hk i ≠ i.castSucc ∧ back hk i ≠ i.succ := by
  have hh : ((back hk i).val + 1) % (k+1) = i.val := congrArg Fin.val (offset₁ hk i)
  have ht (j : D k) : (j.val + 1) % (k+1) =
      if j.val + 1 < k+1 then j.val+1 else 0 := by
    split
    next h => exact Nat.mod_eq_of_lt h
    next h => rw [show j.val+1 = k+1 by omega,Nat.mod_self]
  rw [ht] at hh
  split at hh <;> constructor <;> intro he <;> have := congrArg Fin.val he <;>
    simp only [Fin.val_succ,Fin.val_castSucc] at this <;> omega

theorem size : Fintype.card (F k h) = Fintype.card (E k h) := by
  simp [F,E,D,Place]; omega

theorem vertices_count : Fintype.card (V k h) = 5*(k+1)+2+h := by
  simp [V,Public,Place,Switch.Site,D]; omega

end OB.Rim.Short
end
#print axioms OB.Rim.Short.prior
#print axioms OB.Rim.Short.size
