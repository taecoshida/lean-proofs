module
public import JointTrace
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}
variable {H : Type} [AddCommGroup H] (f : Potential (V k h) H O) (hs : (board k h).sparse f)

variable (j : I) (y : V k h → H) (he : ∀ t : Route k h, y (walk j t).1 = y (walk j t).2)
omit [AddCommGroup H] in
include he in
theorem digit_line (i : D k) :
    y (sep (.inl i)) = y (exitV j (.inl i)) ∧
    ∀ r, y (digitStep j i r).1 = y (exitV j (.inl i)) := by
  have a := he (.inl (i,0))
  have b := he (.inl (i,1))
  have c := he (.inl (i,2))
  have d := he (.inl (i,3))
  have e := he (.inl (i,4))
  have g := he (.inl (i,5))
  have u := he (.inl (i,6))
  by_cases w : i.1 = j <;> simp only [walk,digitStep,w,↓reduceIte] at a b c d e g u <;>
    refine ⟨a.trans (b.trans (c.trans (d.trans (e.trans (g.trans u))))),?_⟩ <;>
    intro r <;> fin_cases r <;> simp [digitStep,w,a,b,c,d,e,g,u]

omit [AddCommGroup H] in
include he in
theorem side_line (i : I) :
    y (sep (.inr (.inl i))) = y (exitV j (.inr (.inl i))) ∧
    ∀ r, y (sideStep j i r).1 = y (exitV j (.inr (.inl i))) := by
  have a := he (.inr (.inl (i,0)))
  have b := he (.inr (.inl (i,1)))
  have c := he (.inr (.inl (i,2)))
  simp only [walk,sideStep] at a b c
  refine ⟨a.trans (b.trans c),?_⟩
  intro r
  fin_cases r <;> simp [sideStep,a,b,c]

theorem rigid (hh : f.val (Q j) (Hub j) = 0)
    (e : ∀ t : Route k h, f.val (Q j) (walk j t).1 = f.val (Q j) (walk j t).2)
    (p : P k h) : f.val (Q j) (pub p) = 0 := by
  have H₁ := digit_line j _ e
  have H₂ := side_line j _ e
  have h₁ (s : Slots k h) : f.val (Q j) (sep s) = f.val (Q j) (exitV j s) := by
    rcases s with t|i|a
    · exact (H₁ t).1
    · exact (H₂ i).1
    exact e (.inr (.inr a))
  have h₂ := (line j).force (fun s => f.val (Q j) (sep s)) _ hh (fun s hs =>
    (h₁ s).trans ((next_spoke f j s).trans hs))
  have h₃ (s : Slots k h) : f.val (Q j) (exitV j s) = 0 := (h₁ s).symm.trans (h₂ s)
  obtain ⟨t,ht⟩ := visited j p
  rw [← ht]
  rcases t with ⟨i,r⟩|⟨i,r⟩|a
  · exact ((H₁ i).2 r).trans (h₃ _)
  · exact ((H₂ i).2 r).trans (h₃ _)
  exact h₂ (.inr (.inr a))

include hs in
theorem forced (x : D k → Bool) (e : ∀ u, eval f (form x true u) = 0) :
    ∀ v w, f.val v w = 0 := by
  have db (u : Br k) := double_val f hs u (fun r => e (bridge u r))
  have hv (t : D k) : value f t = 0 := by
    obtain ⟨i,t⟩ := t
    induction t using Fin.induction with
    | zero => exact (eval_root f _ _).symm.trans (e (lock i))
    | succ t ih =>
      exact (db ⟨i,t⟩).1.trans (by change value f ⟨i,t.castSucc⟩ + value f ⟨i,t.castSucc⟩ = 0; rw [ih,zero_add])
  have hc (t : D k) := cell_zero f (b:=x t) (fun r => e (digit t r)) (hv t)
  have hx (u : X k) := outlet_zero f u (fun r => e (extra u r)) (hc u.1)
  have hf (j i : I) : f.val (Q i) (Hub j) = 0 := by
    apply (path j).force (fun r => f.val (Q r) (Hub j)) 0 rfl _ i
    intro r hr
    have hh : eval f (fanFace j r) = 0 := e (fan j r)
    rw [fan_step f hs,hr,sub_zero] at hh
    exact hh
  have hab (j i : I) : f.val (left i) (right i j) = 0 := by
    have hh : eval f (left i,Hub i,right i j) = 0 := e (ear j i)
    rwa [ear_eq f hs,neg_eq_zero] at hh
  have hz (j : I) (t : Route k h) : f.val (walk j t).1 (walk j t).2 = 0 := by
    rcases t with ⟨i,r⟩|⟨i,r⟩|a
    · have a : f.val (C i) (Zt i) = 0 := hc i 8
      have b : f.val (C i) (L i j) = 0 := hx (i,j,false) 2
      have c : f.val (C i) (R i j) = 0 := hx (i,j,true) 2
      simp [walk,base_digit f hs,a,c,f.flip (L i j) (C i),b]
    · simp [walk,base_side f hs,hab]
    exact final_zero f hs j (.inr (.inr a)) (x:=sep (.inr (.inr a))) (by intro q; cases q)
  have hy (j : I) (t : Route k h) : f.val (Q j) (walk j t).1 = f.val (Q j) (walk j t).2 := by
    have a : eval f (Q j,walk j t) = 0 := e (run j t)
    rwa [eval,hz,add_zero,sub_eq_zero] at a
  apply Edges.zero _ f hs
  rintro (⟨i,t⟩|⟨i,t⟩|⟨i,t⟩|⟨j,i⟩|⟨j,i⟩|⟨j,p⟩)
  · exact hc i t
  · exact (db i).2 (hv _) t
  · exact hx i t
  · exact hab j i
  · exact hf j i
  exact rigid f j (hf j j) (hy j) p
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.forced
