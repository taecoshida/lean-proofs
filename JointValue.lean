module
public import JointForce
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

def bits (d : I → ℕ) (i : D k) := (d i.1).testBit i.2.val
def perturb (w : F k h → ℤ) (j : I) (t : D k) :=
  if t.1 = j then w (digit t 8) - w (digit t 5)
  else w (extra (t,j,false) 2) - w (extra (t,j,true) 2)
def errors (w : F k h → ℤ) (j : I) :=
  (∑ t, perturb w j t) - (∑ i, w (ear j i)) - (∑ i, w (fan j i)) - ∑ t, w (run j t)
def permitted (w : F k h → ℤ) :=
  (∀ i j, w (bridge i j) = 0) ∧ (∀ i j, j ≠ 5 → j ≠ 8 → w (digit i j) = 0) ∧
  (∀ x r, r ≠ 2 → w (extra x r) = 0)

variable {d : I → ℕ} (f : Potential (V k h) ℤ O) (hs : (board k h).sparse f)
    (w : F k h → ℤ) (hw : permitted w)
    (he : ∀ i, eval f (form (bits d) true i) = w i)

include hs hw he
theorem value_eq (i : I) (r : Fin (k i + 1)) :
    value f ⟨i,r⟩ = 2^r.val * w (lock i) := by
  induction r using Fin.induction with
  | zero =>
    have hh : value f ⟨i,0⟩ = w (lock i) := (eval_root f _ _).symm.trans (he (lock i))
    simp [hh]
  | succ r ih =>
    have hg (a) : eval f (bridgeFace (k:=k) ⟨i,r⟩ a) = 0 :=
      (he (bridge ⟨i,r⟩ a)).trans (hw.1 _ _)
    have eq := (double_val f hs ⟨i,r⟩ hg).1
    change value f ⟨i,r.succ⟩ = value f ⟨i,r.castSucc⟩ + value f ⟨i,r.castSucc⟩ at eq
    rw [eq,ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

theorem inc_eq (j : I) (t : D k) :
    inc f j t =
      (if t.1 = j then (if bits d t then (2:ℤ)^t.2.val * w (lock j) else 0) else 0)
      + perturb w j t := by
  unfold inc perturb
  by_cases e : t.1 = j
  · simp only [e,↓reduceIte]
    have hb (r) : eval f (cell (bits d t) t r) = w (digit t r) := he (digit t r)
    have hv : value f t = 2^t.2.val * w (lock j) := by
      rw [← e]
      exact value_eq f hs w hw he t.1 t.2
    rw [numeric_cell f t (bits d t) (fun r h₁ h₂ => (hb r).trans (hw.2.1 t r h₁ h₂)),
      hv,hb,hb]
    abel
  simp only [e,↓reduceIte,zero_add]
  have hr (b : Bool) : f.val (C t) (U (t,j,b)) = f.val (A t) (B t) - f.val (A t) (C t) -
      w (extra (t,j,b) 2) := by
    have hb (r) : eval f (outlet (t,j,b) r) = w (extra (t,j,b) r) := he (extra (t,j,b) r)
    rw [numeric_out f (t,j,b) ((hb 0).trans (hw.2.2 _ _ (by decide))),hb,hb,
      hw.2.2 _ 3 (by decide),add_zero]
  rw [f.flip,show L (h:=h) t j = U (t,j,false) from rfl,
    show R (h:=h) t j = U (t,j,true) from rfl,hr,hr]
  abel

theorem compute (lim : ∀ i, d i < 2^(k i + 1)) (j : I) :
    eval f (form (bits d) false (lock j)) = (d j:ℤ) * w (lock j) + errors w j := by
  have ht : (∑ t, inc f j t) = (d j:ℤ) * w (lock j) + ∑ t, perturb w j t := by
    simp only [inc_eq f hs w hw he,sum_add_distrib]
    congr 1
    rw [Fintype.sum_sigma]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp only [↓reduceIte,bits]
      exact Short.expansion (d j) (lim j) _
    intro i _ hi
    simp [hi]
  have er (i) : f.val (left i) (right i j) = -w (ear j i) := by
    have hh : eval f (left i,Hub i,right i j) = w (ear j i) := he (ear j i)
    rw [ear_eq f hs] at hh
    rw [← hh,neg_neg]
  have hu (i) : eval f (fanFace j i) = w (fan j i) := he (fan j i)
  have hw' (t) : eval f (Q j,walk j t) = w (run j t) := he (run j t)
  have a := walk_sum f hs j
  rw [ht,← fan_sum f hs] at a
  simp only [er,hu,hw',sum_neg_distrib] at a
  change eval f (O,sep (first j),Q j) = _
  rw [eval_root,f.flip,errors,a]
  abel
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.compute
