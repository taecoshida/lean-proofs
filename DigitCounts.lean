module
public import CycleFaces
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

open OB.Switch
def data (k h : ℕ) : Data (Public k h) (D k) where
  o := .inl false
  c i := .inr (.inl i)
  d i := .inr (.inr (.inr (.inl i)))
  reads i := {.inr (.inr (.inl i))}

def present (S : Finset (V k h)) (t : Face (V k h)) := inside S (vertices t)
theorem product (S : Finset (V k h)) (u v w : V k h) :
    present S (u,v,w) = bit S u * bit S v * bit S w := triple S u v w

theorem digit_count (x : Bool) (i : D k) (S : Finset (V k h)) :
    (∑ j : Fin 9, present S (cell x i j)) =
      a S i * b S i * (bit S (C i) + bit S (Dt i) + bit S (Zt i)) +
      bit S (C i) * bit S (Dt i) * bit S (Zt i) +
      term x (bit S O) (bit S (C i)) (bit S (Dt i)) (a S i) (b S i) (bit S (Zt i)) := by
  have eq (f : Fin 9 → ℕ) : ∑ j, f j =
      f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
    simp [Fin.sum_univ_succ];ring
  rw [eq]
  cases x <;> simp only [cell,product,a,b,A,B,term,Bool.false_eq_true,↓reduceIte] <;> ring

theorem fixed (w : D k → Bool) (S : Finset (V k h)) (p : Public k h) :
    bit (flip w S) (.inl p) = bit S (.inl p) :=
  congrFun (ext_flip w S) p

theorem special_match (x y : D k → Bool) (S : Finset (V k h)) (i : D k) :
    let w := gate (data k h) x y S
    ∑ j, present S (cell (x i) i j) = ∑ j, present (flip w S) (cell (y i) i j) := by
  intro w
  have boo (v : V k h) : bit S v = 0 ∨ bit S v = 1 := by unfold bit; split <;> simp
  have H := step (x i) (y i) _ _ _ (a S i) (b S i) (bit S (Zt i)) (boo O) (boo (C i)) (boo (Dt i))
  have H' : term (x i) (bit S O) (bit S (C i)) (bit S (Dt i)) (a S i) (b S i) (bit S (Zt i)) =
      term (y i) (bit S O) (bit S (C i)) (bit S (Dt i))
        (if w i then b S i else a S i) (if w i then a S i else b S i) (bit S (Zt i)) := H
  rw [digit_count,digit_count,a_flip,b_flip,fixed w S (.inl false),
    fixed w S (.inr (.inl i)),fixed w S (.inr (.inr (.inr (.inl i)))),
    fixed w S (.inr (.inr (.inl i))),H']
  cases e : w i <;> simp [mul_comm]

end OB.Rim.Short
end
#print axioms OB.Rim.Short.special_match
