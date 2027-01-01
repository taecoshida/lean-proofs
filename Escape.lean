module
public import Window
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

theorem volume (x : Site d) (r : ℕ) : #(box x r) = (2*r+1)^d := by
  unfold box
  rw [card_image_of_injective]
  · simp
  intro a b he
  funext i
  apply Fin.ext
  have h := congrFun he i
  dsimp at h
  omega

theorem degree (A : World d) : #(nearSet A) ≤ #A * (d*2) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  let f := fun z : Fin d × Bool => x + (Pi.single z.1 (if z.2 then 1 else -1) : Site d)
  have h : (nbr_finite x).toFinset = univ.image f := by ext; simp [nbr,f]
  rw [h]
  simpa using (card_image_le (f:=f) (s:=univ))

def padded (S : World d) (r : ℕ) := S.biUnion fun x => box x r
theorem padding (S : World d) (r : ℕ) :
    #(padded S r) ≤ #S * (2*r+1)^d := by
  refine card_biUnion_le.trans ?_
  simp [volume]

theorem no_pad (h : x ∉ padded S r) (hy : y ∈ box x r) : y ∉ S :=
  fun hh => h (mem_biUnion.mpr ⟨y,hh,box_mem.mpr (Links.flip (box_mem.mp hy))⟩)

theorem drift (hc : ∀ i ∈ F, i ∉ S → ∀ j ∈ nbr i, j ∈ F)
    (x : Site d) : #(F.filter fun i => i+x ∉ F) ≤ dist1 x * #S := by
  induction x using WellFounded.induction (measure dist1).wf with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz,filter_false_of_mem]
    obtain ⟨y,hy,he⟩ : ∃ y, dist1 y < dist1 x ∧ x ∈ nbr y := by
      have hi := one_norm x 0
      simp only [sub_zero] at hi
      rcases preceding x (r:=dist1 x) ⟨hz,by simpa [inside] using hi⟩ with hh|⟨y,_,hl,h⟩
      · refine ⟨0,?_,hh⟩
        simp only [dist1,Pi.zero_apply,Int.natAbs_zero,sum_const_zero]
        by_contra! h
        exact hz (funext fun i => by
          have := hi i; simp at this; change (x i).natAbs ≤ dist1 x at this
          change dist1 x ≤ 0 at h; simp; omega)
      exact ⟨y,hl,h⟩
    have sub : (F.filter fun i => i+x ∉ F) ⊆
        (F.filter fun i => i+y ∉ F) ∪ S.image (fun j => j-y) := by
      intro i hi
      obtain ⟨hf,hn⟩ := mem_filter.mp hi
      by_cases h : i+y ∈ F
      · apply mem_union_right
        refine mem_image.mpr ⟨i+y,?_,add_sub_cancel_right i y⟩
        by_contra h'
        apply hn (hc _ h h' (i+x) ?_)
        obtain ⟨a,rfl⟩ := he
        exact ⟨a,add_assoc _ _ _⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hf,h⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (ih y hy) card_image_le).trans ?_))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hy

theorem count_drift (hc : ∀ i ∈ F, i ∉ S → ∀ j ∈ nbr i, j ∈ F)
    (r : ℕ) (hr : 2 * #F ≤ (2*r+1)^d) : #F ≤ 2 * (d*r*#S) := by
  let B := box (0 : Site d) r
  have h (x) (hx : x ∈ B) : #F ≤ #(F.filter fun i => i+x ∈ F) + d*r*#S := by
    have hl : dist1 x ≤ d*r := by
      have := sum_le_sum (s:=univ) (fun i _ => box_mem.mp hx i)
      simpa [dist1] using this
    have hh := (drift hc x).trans (Nat.mul_le_mul_right #S hl)
    have := card_filter_add_card_filter_not (s:=F) (fun i => i+x ∈ F)
    omega
  have hi : ∑ x ∈ B, #(F.filter fun i => i+x ∈ F) ≤ #F * #F := by
    have aux {α : Type} (A : Finset α) (P : α → Prop) [DecidablePred P] :
        #(A.filter P) = ∑ x ∈ A, if P x then 1 else 0 := by simp
    simp only [aux]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [← aux]
    exact card_le_card_of_injOn (fun x => i+x) (fun _ hx => (mem_filter.mp hx).2)
      (add_right_injective i).injOn
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  have hh : 2 * #F ≤ #B := by rwa [show #B = _ from volume _ _]
  by_contra! hn
  have hb : 0 < #B := by omega
  have := Nat.mul_lt_mul_of_pos_left hn hb
  nlinarith [Nat.mul_le_mul_right #F hh]

theorem escape (hd : 1 ≤ d) (hn : 1 ≤ n) (hw : n^d ≤ #W)
    (hs : 4 * d * #S < n^(d-1)) (V : World d) :
    ∃ x ∈ reach (V \ S) W, x ∉ V := by
  by_contra! ha
  let F := reach (V \ S) W
  have hc : ∀ i ∈ F, i ∉ S → ∀ j ∈ nbr i, j ∈ F :=
    fun i hi h _ he => push hi (mem_sdiff.mpr ⟨ha i hi,h⟩) he
  let m := n^(d-1)
  have hm : 0 < m := pow_pos hn _
  have hf : n*m ≤ #F := by
    rw [show n*m = n^d by unfold m;rw [← pow_succ',Nat.sub_add_cancel hd]]
    exact hw.trans (card_le_card start)
  have hm' : m ≤ #F := by nlinarith
  let k := #F/m + 1
  have hk : #F ≤ k*m := by
    have := Nat.mod_add_div #F m
    have := Nat.mod_lt #F hm
    unfold k; nlinarith
  have hl : k*m ≤ 2*#F := by
    unfold k; nlinarith [Nat.div_mul_le_self #F m]
  have hnk : n ≤ k := le_of_mul_le_mul_right (hf.trans hk) hm
  have hh : 2 * #F ≤ (2*k+1)^d := by
    refine (Nat.mul_le_mul_left 2 hk).trans ?_
    rw [← mul_assoc,← Nat.sub_add_cancel hd,pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have hi := count_drift hc k hh
  have := Nat.mul_lt_mul_of_pos_left hs (show 0 < k by omega)
  unfold m at hl
  nlinarith

end
end Shore
#print axioms Shore.escape
