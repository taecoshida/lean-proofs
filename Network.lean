module
public import GroupFamily
@[expose] public section

/-! Arithmetic with oriented edges. No ambient size is assumed at this stage.
Absent edges have value zero, and each triangle gives one addition law. -/
open Finset
namespace Triangular
abbrev Edge := ℕ × ℕ
abbrev Tri := ℕ × ℕ × ℕ
variable {X H : Type} [AddCommGroup X] [AddCommGroup H]

def law (w : Edge → H) (t : Tri) :=
  w (t.1,t.2.2) = w (t.1,t.2.1) + w (t.2.1,t.2.2)

def good (R : Finset Edge) (T : Finset Tri) (w : Edge → H) :=
  (∀ p, p ∉ R → w p = 0) ∧ ∀ t ∈ T, law w t

structure Net (X : Type) [AddCommGroup X] (b : ℕ) where
  R : Finset Edge
  T : Finset Tri
  w : Edge → X
  edges : ∀ p ∈ R, p.1 < p.2
  triangles : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  balance : T.card + b ≤ R.card
  ok : good R T w
  lift : ∀ (H : Type) [AddCommGroup H] (g : Edge → H), good R T g →
    ∃ f : X →ₗ[ℤ] H, ∀ p ∈ R, f (w p) = g p
  unique : ∀ (H : Type) [AddCommGroup H] (f g : X →ₗ[ℤ] H),
    (∀ p ∈ R, f (w p) = g (w p)) → f = g

variable {b : ℕ} (D : Net X b)
def Net.below (n : ℕ) := (∀ p ∈ D.R, p.2 < n) ∧ (∀ t ∈ D.T, t.2.2 < n)

theorem Net.bound : ∃ n, D.below n :=
  ⟨D.R.sup Prod.snd + D.T.sup (fun t => t.2.2) + 1,
    fun _ hp => Nat.lt_succ_of_le ((le_sup (f:=Prod.snd) hp).trans (Nat.le_add_right _ _)),
    fun _ ht => Nat.lt_succ_of_le ((le_sup (f:=fun t => t.2.2) ht).trans (Nat.le_add_left _ _))⟩

def Net.extendsTo (E : Net X b) := ∀ p ∈ D.R, p ∈ E.R ∧ E.w p = D.w p

variable {D} {E F : Net X b}
theorem Net.ident (D : Net X b) : D.extendsTo D := fun _ h => ⟨h,rfl⟩

theorem Net.extendsTo.trans (h : D.extendsTo E) (k : E.extendsTo F) : D.extendsTo F :=
  fun p hp => ⟨(k p (h p hp).1).1,((k p (h p hp).1).2).trans (h p hp).2⟩

def Net.has (D : Net X b) (x : X) := ∃ p ∈ D.R, D.w p = x

theorem Net.has.keep {x : X} (hx : D.has x) (h : D.extendsTo E) : E.has x := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨p,(h p hp).1,(h p hp).2⟩

def added (u v : Edge) (n : ℕ) : Finset Edge :=
  {(u.1,n+1),(n,n+1),(v.1,n+2),(n,n+2),(n+1,n+2)}

def steps (u v : Edge) (n : ℕ) : Finset Tri :=
  {(u.1,u.2,n+1),(u.1,n,n+1),(v.1,v.2,n+2),(v.1,n,n+2),(n,n+1,n+2)}

def newWeight (u v : Edge) (n : ℕ) (w : Edge → X) (p : Edge) : X :=
  if p.2 < n then w p else
  if p = (u.1,n+1) ∨ p = (n,n+1) then w u else
  if p = (v.1,n+2) ∨ p = (n,n+2) then w v else
  if p = (n+1,n+2) then w v - w u else 0

end Triangular
