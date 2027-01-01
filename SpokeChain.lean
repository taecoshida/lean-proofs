module
public import CycleFaces
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Short
open OB.Sites
variable {k h m : ℕ} (hk : 4 ≤ k+1)

variable (x : D k → Bool) {H : Type} [AddCommGroup H] (g : Potential (V k h) H O)
    (hs : (net hk).sparse g)

theorem forced (hs : (net hk).sparse g) (hg : ∀ i, eval g (forms hk x true i) = 0)
    (u v : V k h) : g.val u v = 0 := by
  have hz (i : D k) : value g i = 0 := by
    induction i using Fin.induction with
    | zero => exact (eval_root g _ _).symm.trans (hg lock)
    | succ i ih =>
      rw [(doubling hk g hs i (fun j => hg (bridge i j))).1,ih,add_zero]
  have hd (i : D k) := cell_zero g (b:=x i) (fun j => hg (digit i j)) (hz i)
  have step (i : D k) (hc : g.val Q (C i) = 0) :
      g.val Q (Zt i) = 0 ∧ g.val Q (far hk i) = 0 := by
    have a : g.val Q (C i) + g.val (C i) (Zt i) = g.val Q (Zt i) :=
      sub_eq_zero.mp (hg (read i))
    have b : g.val Q (Zt i) + g.val (Zt i) (far hk i) = g.val Q (far hk i) :=
      sub_eq_zero.mp (hg (move i))
    have hc' : g.val (C i) (Zt i) = 0 := hd i 8
    rw [hc,hc',add_zero] at a
    rw [← a,outgoing hk g hs,add_zero] at b
    exact ⟨a.symm,b.symm⟩
  have hc (i : D k) : g.val Q (C i) = 0 := by
    induction i using Fin.induction with
    | zero => exact (eval_root g _ _).symm.trans (hg start)
    | succ i ih =>
      have e : g.val Q (far hk i.castSucc) + g.val (far hk i.castSucc) (C i.succ) =
          g.val Q (C i.succ) := sub_eq_zero.mp (hg (link i))
      have hi := incoming hk g hs i.castSucc
      rw [move_one] at hi
      rw [← e,(step _ ih).2,hi,add_zero]
  have he (i : Fin (h+1)) : g.val Q (endpt i) = 0 := by
    induction i using Fin.induction with
    | zero => exact hc 0
    | succ i ih =>
      have e : g.val Q (endpt i.succ) + g.val (endpt i.succ) (endpt i.castSucc) =
          g.val Q (endpt i.castSucc) := sub_eq_zero.mp (hg (extra i))
      rwa [blank_end hk g hs,ih,add_zero] at e
  apply Edges.zero _ _ hs
  rintro (⟨i,j⟩|⟨i,j⟩|p)
  · exact hd i j
  · exact (doubling hk g hs i (fun t => hg (bridge i t))).2 (hz i.castSucc) j
  change g.val Q (pub p) = 0
  rcases p with i|i|i|i
  · exact hc i
  · exact (step i (hc i)).1
  · obtain ⟨j,rfl⟩ := (Sites.rot hk 3).surjective i
    exact (step j (hc j)).2
  simpa only [endpt,Fin.cases_succ,pad] using he i.succ

theorem telescope {n : ℕ} (f : Fin (n+1) → ℤ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have hi := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [sum_sub_distrib]; omega

variable (f : Potential (V k h) ℤ O)
def flux (w : F k h → ℤ) :=
  (∑ i, (w (read i) + w (move i))) + (∑ i, w (link i)) + (∑ j, w (extra j))

theorem rim_sum (hs : (net hk).sparse f) :
    eval f (forms hk x false lock) + flux (fun u => eval f (forms hk x true u)) =
      ∑ i, f.val (C i) (Zt i) := by
  have hr (i : D k) : eval f (forms hk x true (read i)) + eval f (forms hk x true (move i)) =
      f.val (C i) (Zt i) + (f.val Q (C i) - f.val Q (far hk i)) := by
    simp only [forms,read,move,eval,outgoing hk f hs]
    abel
  have hl (i : Fin k) : eval f (forms hk x true (link i)) =
      f.val Q (far hk i.castSucc) - f.val Q (C i.succ) := by
    have hi := incoming hk f hs i.castSucc
    rw [move_one] at hi
    simp only [forms,link,eval,hi,add_zero]
  have he (i : Fin h) : eval f (forms hk x true (extra i)) =
      f.val Q (endpt i.succ) - f.val Q (endpt i.castSucc) := by
    simp only [forms,extra,eval,blank_end hk f hs,add_zero]
  have hh : eval f (forms hk x false lock) =
      f.val Q (far hk (Fin.last k)) - f.val Q (endpt (Fin.last h)) := by
    simp [forms,lock,eval,finish hk f hs]
  rw [hh,flux]
  simp only [hr,hl,he]
  rw [telescope (fun i => f.val Q (endpt i)),show endpt (k:=k) (h:=h) 0 = C 0 from rfl,
    sum_add_distrib,sum_sub_distrib,sum_sub_distrib,Fin.sum_univ_succ (fun i => f.val Q (C i)),
    Fin.sum_univ_castSucc (fun i => f.val Q (far hk i))]
  abel

end OB.Rim.Short
end
#print axioms OB.Rim.Short.forced
#print axioms OB.Rim.Short.rim_sum
