module
public import JointTest
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

open OB.Switch
def data (k : I → ℕ) (h : ℕ) : Data (Public k h) (D k) where
  o := none
  c i := some (.inr (.inr (.inl i)))
  d i := some (.inr (.inr (.inr (.inl i))))
  reads i := insert (some (.inr (.inr (.inr (.inr (.inl i))))))
    (univ.image (fun p : I × Bool =>
      some (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((dx k).col p.1 i,p.2))))))))))

def present (S : Finset (V k h)) (t : Face (V k h)) := inside S (vertices t)
omit [Fintype I] in
theorem product (S : Finset (V k h)) (u v w : V k h) :
    present S (u,v,w) = bit S u * bit S v * bit S w := triple S u v w

omit [Fintype I] in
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

omit [Fintype I] in
theorem fixed (w : D k → Bool) (S : Finset (V k h)) (p : Public k h) :
    bit (flip w S) (.inl p) = bit S (.inl p) :=
  congrFun (ext_flip w S) p

set_option maxHeartbeats 280000 in
theorem special_match (x y : D k → Bool) (S : Finset (V k h)) (i : D k) :
    let w := gate (data k h) x y S
    ∑ j, present S (cell (x i) i j) = ∑ j, present (flip w S) (cell (y i) i j) := by
  intro w
  have boo (v : V k h) : bit S v = 0 ∨ bit S v = 1 := by unfold bit; split <;> simp
  have H := step (x i) (y i) _ _ _ (a S i) (b S i) (bit S (Zt i)) (boo O) (boo (C i)) (boo (Dt i))
  have H' : term (x i) (bit S O) (bit S (C i)) (bit S (Dt i)) (a S i) (b S i) (bit S (Zt i)) =
      term (y i) (bit S O) (bit S (C i)) (bit S (Dt i))
        (if w i then b S i else a S i) (if w i then a S i else b S i) (bit S (Zt i)) := H
  have hO : bit (flip w S) O = bit S O := fixed w S _
  have hC : bit (flip w S) (C i) = bit S (C i) := fixed w S _
  have hD : bit (flip w S) (Dt i) = bit S (Dt i) := fixed w S _
  have hZ : bit (flip w S) (Zt i) = bit S (Zt i) := fixed w S _
  rw [digit_count,digit_count,a_flip,b_flip,hO,hC,hD,hZ,H']
  have hh (a b : ℕ) (z : Bool) : (if z then b else a) * (if z then a else b) = a*b := by
    cases z <;> simp [mul_comm]
  rw [hh]

theorem outlet_count (u : X k) (S : Finset (V k h)) :
    (∑ r, present S (outlet u r)) = bit S (U u) *
     (a S u.1 * b S u.1 + a S u.1 * (bit S (C u.1) + bit S (Dt u.1)) + bit S O * b S u.1) := by
  have eq (p : Fin 4 → ℕ) : ∑ r, p r = p 0 + p 1 + p 2 + p 3 := by
    simp [Fin.sum_univ_succ]; ring
  rw [eq]
  simp only [outlet,product,a,b,A,B]
  ring

set_option maxHeartbeats 280000 in
theorem extra_match (x y : D k → Bool) (S : Finset (V k h)) (u : X k) :
    let w := gate (data k h) x y S
    ∑ r, present S (outlet u r) = ∑ r, present (flip w S) (outlet u r) := by
  intro w
  have hO : bit (flip w S) O = bit S O := fixed w S _
  have hC : bit (flip w S) (C u.1) = bit S (C u.1) := fixed w S _
  have hD : bit (flip w S) (Dt u.1) = bit S (Dt u.1) := fixed w S _
  have hU : bit (flip w S) (U u) = bit S (U u) := fixed w S _
  rw [outlet_count,outlet_count,a_flip,b_flip,hU,hO,hC,hD]
  by_cases e : w u.1 = true
  · have hw : bit S O = 1 ∧ bit S (C u.1) ≠ bit S (Dt u.1) := (of_decide_eq_true e).2
    have boo (v : V k h) : bit S v = 0 ∨ bit S v = 1 := by unfold bit; split <;> simp
    have hc := boo (C u.1)
    have hd := boo (Dt u.1)
    have eq : bit S (C u.1) + bit S (Dt u.1) = bit S O := by omega
    simp only [e,↓reduceIte,eq]
    ring
  simp [e]
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.extra_match
