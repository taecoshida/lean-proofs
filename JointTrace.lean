module
public import JointWalk
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}
variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O) (hs : (board k h).sparse f)

def inc (j : I) (t : D k) :=
  if t.1 = j then f.val (C t) (Zt t) else f.val (L t j) (C t) + f.val (C t) (R t j)

omit [DecidableEq I] in
theorem next_spoke (j : I) (s : Slots k h) :
    f.val (Q j) (exitV j s) =
    (line j).after (fun p => f.val (Q j) (sep p)) (f.val (Q j) (Hub j)) s := by
  unfold exitV Chain.after
  cases (line j).next s <;> rfl

include hs
omit [DecidableEq I] in
theorem fan_step (j i : I) :
    eval f (fanFace j i) = f.val (Q i) (Hub j) -
      (path j).after (fun l => f.val (Q l) (Hub j)) 0 i := by
  unfold fanFace Chain.after
  cases (path j).next i with
  | none => simp [eval_root]
  | some l =>
    have h : f.val (Q i) (Q l) = 0 := zero f hs (fun h => h)
    simp [eval,h,f.flip (Hub j) (Q l),sub_eq_add_neg]

omit [DecidableEq I] in
theorem fan_sum (j : I) :
    ∑ i, eval f (fanFace j i) = f.val (Q j) (Hub j) := by
  simp only [fan_step f hs,(path j).total,sub_zero]

omit [DecidableEq I] in
theorem ear_eq (j i : I) :
    eval f (left i,Hub i,right i j) = - f.val (left i) (right i j) := by
  have a : f.val (left i) (Hub i) = 0 := zero f hs (fun h => h)
  have b : f.val (Hub i) (right i j) = 0 := zero f hs (fun h => h)
  simp [eval,a,b]

omit [DecidableEq I] in
theorem final_zero (j : I) (s : Slots k h) {x : V k h} (hx : label x ≠ .center) :
    f.val x (exitV j s) = 0 := by
  apply zero f hs
  unfold exitV
  cases (line j).next s <;> cases e : label x <;> first | exact fun h => h | exact (hx e).elim

theorem base_digit (j : I) (t : D k) (r : Fin 7) :
    f.val (digitStep j t r).1 (digitStep j t r).2 =
      if t.1 = j then (if r = 1 then f.val (C t) (Zt t) else 0)
      else (if r = 1 then f.val (L t j) (C t) else if r = 2 then f.val (C t) (R t j) else 0) := by
  by_cases e : t.1 = j <;> fin_cases r <;> simp [digitStep,e]
  all_goals first | exact zero f hs (fun h => h) | exact (free f hs _).2.2 | exact final_zero f hs _ _ (by intro he; cases he)

omit [DecidableEq I] in
theorem base_side (j i : I) (r : Fin 3) :
    f.val (sideStep j i r).1 (sideStep j i r).2 =
      if r = 1 then f.val (left i) (right i j) else 0 := by
  fin_cases r <;> simp [sideStep]
  · exact zero f hs (fun h => h)
  exact final_zero f hs _ _ (by intro he; cases he)

theorem digit_sum (j : I) (t : D k) :
    ∑ r, eval f (Q j,digitStep j t r) =
      (f.val (Q j) (sep (.inl t)) - f.val (Q j) (exitV j (.inl t))) + inc f j t := by
  simp only [eval,base_digit f hs,Fin.sum_univ_succ,Fin.sum_univ_zero]
  by_cases e : t.1 = j <;> simp [digitStep,e,inc] <;> abel

omit [DecidableEq I] in
theorem side_sum (j i : I) :
    ∑ r, eval f (Q j,sideStep j i r) =
      (f.val (Q j) (sep (.inr (.inl i))) - f.val (Q j) (exitV j (.inr (.inl i)))) +
        f.val (left i) (right i j) := by
  simp only [eval,base_side f hs,Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [sideStep]
  abel

theorem walk_sum (j : I) :
    ∑ t, eval f (Q j,walk j t) =
      (f.val (Q j) (sep (first j)) - f.val (Q j) (Hub j)) +
      (∑ t, inc f j t) + ∑ i, f.val (left i) (right i j) := by
  have he := (line (k:=k) (h:=h) j).total (fun p => f.val (Q j) (sep p)) (f.val (Q j) (Hub j))
  have hh (s : Slots k h) : eval f (Q j,sep s,exitV j s) =
      f.val (Q j) (sep s) - f.val (Q j) (exitV j s) := by
    simp only [eval,final_zero f hs j s (x:=sep s) (by intro e; cases e),add_zero]
  rw [← he]
  simp only [Route,Slots,Fintype.sum_sum_type,Fintype.sum_prod_type,hh,← next_spoke,walk,
    digit_sum f hs,side_sum f hs,sum_add_distrib]
  abel
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.walk_sum
