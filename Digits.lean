module
public import Cut
@[expose] public section

noncomputable section
namespace OB
open Finset
namespace Digit
/-- Equations in a fixed row of the inverse cut basis. -/
structure Cell (b : Bool) (p : ℤ) where
  R : ℤ
  Ac : ℤ
  Ad : ℤ
  Bc : ℤ
  Bd : ℤ
  x : ℤ
  y : ℤ
  L : ℤ
  c : R + Bc = Ac
  d : R + Bd = Ad
  l : R = L
  cx : Ac + x = L
  dy : Ad + y = L
  z : x - y = p
  killA : (if b then Ac else Ad) = 0
  killB : (if b then Bd else Bc) = 0

variable {p : ℤ} {b : Bool}
theorem read (D : Cell b p) : D.x = if b then p else 0 := by
  obtain ⟨R,Ac,Ad,Bc,Bd,x,y,L,c,d,l,cx,dy,z,ka,kb⟩ := D
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at ka kb ⊢ <;> omega

theorem duplicate (D : Cell b p) {x y L : ℤ}
    (h : D.R = L) (hx : D.Ac + x = L) (hy : D.Ad + y = L) :
    x = D.x ∧ y = D.y := by
  have := D.cx
  have := D.dy
  have := D.l
  omega

theorem cancel (D : Cell b p) (l r : ℤ) (hl : D.Ac + l = D.R) (hr : D.Ac + r = D.R) :
    -l + r = 0 := by omega

theorem double {n cd dc cw wd : ℤ}
    (h₁ : p + dc = 0) (h₂ : p = cd) (h₃ : -dc = cw) (h₄ : cd = wd)
    (h₅ : cw + wd = n) : n = p+p := by omega

/-- Actual outputs are linked by the five bridge relations. -/
inductive Output : ℕ → ℕ → ℤ → ℤ → Prop
  | nil (p : ℤ) : Output 0 0 p 0
  | cons {k d : ℕ} {p n cd dc cw wd t : ℤ}
      (D : Cell (decide (d % 2 = 1)) p)
      (h₁ : p + dc = 0) (h₂ : p = cd) (h₃ : -dc = cw) (h₄ : cd = wd)
      (h₅ : cw + wd = n)
      (tail : Output k (d/2) n t) : Output (k+1) d p (D.x+t)

theorem decode {k d : ℕ} {p x : ℤ} (h : Output k d p x) : x = (d : ℤ) * p := by
  induction h with
  | nil => simp
  | @cons k d p n cd dc cw wd t D h₁ h₂ h₃ h₄ h₅ _ ih =>
    rw [read D,ih,double h₁ h₂ h₃ h₄ h₅]
    have eq : (d : ℤ) = (d%2 : ℕ) + 2 * ((d/2 : ℕ) : ℤ) := by omega
    have bit : (if decide (d % 2 = 1) then p else 0) = ((d%2 : ℕ) : ℤ) * p := by
      rcases (by omega : d%2 = 0 ∨ d%2 = 1) with e|e <;> simp [e]
    rw [bit]
    linear_combination -p * eq

def cell (b : Bool) (p : ℤ) : Cell b p := by
  cases b
  · exact ⟨-p,-p,0,0,p,0,-p,-p,by omega,by omega,rfl,by omega,by omega,by omega,rfl,rfl⟩
  · exact ⟨p,0,p,-p,0,p,0,p,by omega,by omega,rfl,by omega,by omega,by omega,rfl,rfl⟩

theorem exists_output (k d : ℕ) (p : ℤ) (lt : d < 2^k) : ∃ x, Output k d p x := by
  induction k generalizing d p with
  | zero =>
    simp only [pow_zero] at lt
    obtain rfl : d = 0 := by omega
    exact ⟨_,.nil p⟩
  | succ k ih =>
    rw [pow_succ] at lt
    obtain ⟨t,h⟩ := ih (d/2) (p+p) (by omega)
    exact ⟨_,.cons (cell _ p) (dc := -p) (cd := p) (cw := p) (wd := p)
      (by omega) rfl (by omega) rfl rfl h⟩

end Digit
end OB
