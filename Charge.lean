module
public import Signs
@[expose] public section

open Finset HomotopyTypes Interference
namespace N.Frame
variable {n r L : ℕ} (P : Frame n r L) (b : ℕ → Bool) (T : ∀ s d, Table s d)
def rho (u : Fin (L+1) × {e : Edge // e.1 < e.2}) := P.face (P.B u.1.val) u.2.val
lemma rhoInj : Function.Injective P.rho := by
  rintro ⟨⟨i,hi⟩,⟨e,he⟩⟩ ⟨⟨j,hj⟩,⟨f,hf⟩⟩ eq
  have i' : i ≤ L := by omega
  have j' : j ≤ L := by omega
  obtain ⟨a,c⟩ := P.uniq (P.bs i') (P.bs j') he hf eq
  have := P.binj i' j' a
  subst i; subst e; rfl
noncomputable def C : Face n → ℤ :=
  Function.extend P.rho (fun u => P.v b u.1.val u.2.val T) (fun _ => 0)
lemma ce {i} (hi : i ≤ L) {e : Edge} (he : e.1 < e.2) :
    P.C b T (P.face (P.B i) e) = P.v b i e T :=
  P.rhoInj.extend_apply _ _ (⟨⟨i,by omega⟩,⟨e,he⟩⟩)
lemma supp : P.Support (P.C b T) := by
  intro q h
  by_cases x : ∃ u, P.rho u = q
  · obtain ⟨u,rfl⟩ := x
    exact ⟨u.1.val,Nat.lt_succ_iff.mp u.1.isLt,u.2.val,u.2.property,rfl⟩
  · exact (h (Function.extend_apply' _ _ _ x)).elim
lemma chargeLink {t} (ht : t < L) (p : Bool) :
    facetSum (P.C b T) (P.face (P.F (t+1)) (inp (t+1) p)) = 0 := by
  rw [P.link (P.supp b T) ht (sorted _ _), ← P.cancel b T ht p]
  apply sum_congr rfl
  intro i hi
  rw [P.ce b T (show i ≤ L by have := mem_range.mp hi; omega) (sorted _ _),smul_eq_mul]
lemma chargeTri {i} (hi : i ≤ L) {a u c}
    (ht : Tri (T (alt i) (b i)).f a u c) :
    facetSum (P.C b T) (P.tri (P.B i) a u c) = 0 := by
  obtain ⟨ha,hu,e⟩ := ht
  rw [P.triSum (P.supp b T) hi ha hu,P.ce b T hi (show (u,c).1 < (u,c).2 from hu),
     P.ce b T hi (show (a,c).1 < (a,c).2 from ha.trans hu),
     P.ce b T hi (show (a,u).1 < (a,u).2 from ha)]
  simp only [v,e,lin,Prod.fst_add,Prod.snd_add]; ring
lemma first (p : Bool) : P.C b T (P.face (P.B 0) (inp 0 p)) = 1 := by
  rw [P.ce b T (Nat.zero_le _) (sorted _ _),P.input]
  cases p <;> simp [atPort,val,orient,slow,fast]
lemma copy (i : ℕ) : P.v b i (crossE (alt i)) T = P.v b i (inp i false) T := by
  simp [v,Table.copy,inp,Table.input,unitVal]
lemma start :
    facetSum (P.C b T) (P.tri (P.B 0) 0 2 3) = 0 := by
  rw [P.triSum (P.supp b T) (Nat.zero_le _) (by decide) (by decide)]
  have he : P.C b T (P.face (P.B 0) (0,2)) = 0 := by
    rw [P.ce b T (Nat.zero_le _) (by decide),v,show (0,2) = ((pr (alt 0) false).1,(pr (alt 0) true).1) by rfl,Table.off]
    simp [lin]
  have hc : P.C b T (P.face (P.B 0) (0,3)) = 1 := by
    change P.C b T (P.face (P.B 0) (crossE (alt 0))) = _
    rw [P.ce b T (Nat.zero_le _) (by decide),P.copy,← P.ce b T (Nat.zero_le _) (sorted _ _),P.first]
  rw [he,hc,show ((2,3) : Edge) = inp 0 true by rfl,P.first]; decide
lemma endSum :
    facetSum (P.C b T) (P.tri (P.B L) (inp L true).1 (inp L true).2 (extra (alt L))) =
      P.orient L * fast P.sys b L := by
  have z := sorted L true
  have e : (inp L true).2 < extra (alt L) := by unfold inp; cases alt L <;> decide
  rw [P.triSum (P.supp b T) le_rfl z e,
    P.ce b T le_rfl (show ((inp L true).2,extra (alt L)).1 < ((inp L true).2,extra (alt L)).2 from e),
    P.ce b T le_rfl (show ((inp L true).1,extra (alt L)).1 < ((inp L true).1,extra (alt L)).2 from z.trans e)]
  change _ - _ + P.C b T (P.face (P.B L) (inp L true)) = _
  rw [P.ce b T le_rfl z,P.input]
  simp [v,inp,(T (alt L) (b L)).kill.1,(T (alt L) (b L)).kill.2,lin,atPort,val]
end N.Frame
