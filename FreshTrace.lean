module
public import FreshFaces
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}
variable (x : D k → Bool) {H : Type} [AddCommGroup H] (g : Potential (Nodes k h) H O)

theorem aux_eq (i : D k) : faces x true (extra (Fin.castAdd h i)) =
    (Q,aux i,C i) := by simp [faces,extra]

theorem tail_eq (i : Fin h) : faces x true (extra (Fin.natAdd (k+1) i)) =
    (Q,lastV i.succ,lastV i.castSucc) := by simp [faces,extra]

theorem unique (hk : 2 ≤ k+1) (hs : (board k h).sparse g) (hg : ∀ i, eval g (faces x true i) = 0)
    (u v : Nodes k h) : g.val u v = 0 := by
  have hz (i : D k) : value g i = 0 := by
    induction i using Fin.induction with
    | zero => exact (eval_root g _ _).symm.trans (hg lock)
    | succ i ih =>
      rw [(double_val g hs i (fun j => hg (bridge i j))).1,ih,add_zero]
  have hd (i : D k) := cell_zero g (b:=x i) (fun j => hg (digit i j)) (hz i)
  have pass (i : D k) (ha : g.val Q (aux i) = 0) : g.val Q (C i) = 0 := by
    have e := hg (extra (Fin.castAdd h i))
    rw [aux_eq,eval] at e
    exact (sub_eq_zero.mp e).symm.trans (by simp only [ha,(free g hs i).2.2,add_zero])
  have step (i : D k) (hc : g.val Q (C i) = 0) :
      g.val Q (Zt i) = 0 ∧ g.val Q (nextD i) = 0 := by
    have a : g.val Q (C i) + g.val (C i) (Zt i) = g.val Q (Zt i) :=
      sub_eq_zero.mp (hg (read i))
    have b : g.val Q (Zt i) + g.val (Zt i) (nextD i) = g.val Q (nextD i) :=
      sub_eq_zero.mp (hg (move i))
    have hc' : g.val (C i) (Zt i) = 0 := hd i 8
    rw [hc,hc',add_zero] at a
    rw [← a,depart g hs hk,add_zero] at b
    exact ⟨a.symm,b.symm⟩
  have ha (i : D k) : g.val Q (aux i) = 0 := by
    induction i using Fin.induction with
    | zero => exact (eval_root g _ _).symm.trans (hg start)
    | succ i ih =>
      have e : g.val Q (nextD i.castSucc) + g.val (nextD i.castSucc) (aux i.succ) =
          g.val Q (aux i.succ) := sub_eq_zero.mp (hg (link i))
      rw [← e,(step _ (pass _ ih)).2,enter g hs,add_zero]
  have hc (i : D k) := pass i (ha i)
  have he (i : Fin (h+1)) : g.val Q (lastV i) = 0 := by
    induction i using Fin.induction with
    | zero => exact ha 0
    | succ i ih =>
      have hh := hg (extra (Fin.natAdd (k+1) i))
      rw [tail_eq] at hh
      have e : g.val Q (lastV i.succ) + g.val (lastV i.succ) (lastV i.castSucc) =
          g.val Q (lastV i.castSucc) := sub_eq_zero.mp hh
      rwa [path g hs,ih,add_zero] at e
  apply Edges.zero _ _ hs
  rintro (⟨i,j⟩|⟨i,j⟩|p)
  · exact hd i j
  · exact (double_val g hs i (fun t => hg (bridge i t))).2 (hz i.castSucc) j
  change g.val Q (pub p) = 0
  rcases p with i|i|i|i
  · exact hc i
  · exact (step i (hc i)).1
  · obtain ⟨j,rfl⟩ := (finRotate (k+1)).surjective i
    exact (step j (hc j)).2
  cases i using Fin.addCases with
  | left j => exact ha j
  | right j => simpa only [lastV,Fin.cases_succ,tailV,Short.pad] using he j.succ

variable (f : Potential (Nodes k h) ℤ O)
theorem trace_sum (hk : 2 ≤ k+1) (hs : (board k h).sparse f) :
    eval f (faces x false lock) + flux (fun u => eval f (faces x true u)) =
      ∑ i, f.val (C i) (Zt i) := by
  have hr (i : D k) : eval f (faces x true (read i)) + eval f (faces x true (move i)) =
      f.val (C i) (Zt i) + (f.val Q (C i) - f.val Q (nextD i)) := by
    simp only [faces,Short.read,move,eval,depart f hs hk]
    abel
  have hl (i : Fin k) : eval f (faces x true (link i)) =
      f.val Q (nextD i.castSucc) - f.val Q (aux i.succ) := by
    simp only [faces,link,eval,enter f hs,add_zero]
  have he (i : Fin h) : eval f (faces x true (extra (Fin.natAdd (k+1) i))) =
      f.val Q (lastV i.succ) - f.val Q (lastV i.castSucc) := by
    rw [tail_eq];simp only [eval,path f hs,add_zero]
  have ha (i : D k) : eval f (faces x true (extra (Fin.castAdd h i))) =
      f.val Q (aux i) - f.val Q (C i) := by
    rw [aux_eq];simp only [eval,(free f hs i).2.2,add_zero]
  have hh : eval f (faces x false lock) =
      f.val Q (nextD (Fin.last k)) - f.val Q (lastV (Fin.last h)) := by
    simp [faces,lock,eval,last_step f hs]
  rw [hh,flux,Fin.sum_univ_add (f:=fun i : Fin (k+1+h) => eval f (faces x true (extra i)))]
  simp only [hr,hl,he,ha]
  rw [telescope (fun i => f.val Q (lastV i)),show lastV (k:=k) (h:=h) 0 = aux 0 from rfl,
    sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    Fin.sum_univ_succ (fun i => f.val Q (aux i)),
    Fin.sum_univ_castSucc (fun i => f.val Q (nextD i))]
  abel

end OB.Rim.Long
end
#print axioms OB.Rim.Long.unique
#print axioms OB.Rim.Long.trace_sum
