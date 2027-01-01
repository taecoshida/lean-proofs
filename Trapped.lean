module
public import Moment
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real

def stuck (V S : World d) (m : ℕ) (A : World d) :=
  reach A S ⊆ V ∧ m ≤ #(reach A S)
def payoff (T V S : World d) (m : ℕ) (q : unitInterval) (F G : World d) :=
  mark (stuck V S m (F ∪ G)) * weight T V (reach (F ∪ G) S) q F

theorem pay_nn (T V S : World d) (m : ℕ) (q : unitInterval) (F G : World d) :
    0 ≤ payoff T V S m q F G := mul_nonneg (mark_pos _) (exp_pos _).le

theorem shut (h : reach (F ∪ B) S ⊆ V) :
    Disjoint (F ∪ B) (reach F (T \ V) ∩ reach (F ∪ B) S) := by
  apply disjoint_left.mpr
  intro i hi hh
  obtain ⟨a,b⟩ := mem_inter.mp hh
  obtain ⟨z,hz,hz'⟩ := backwards a b hi subset_union_left
  exact (mem_sdiff.mp hz).2 (h hz')

theorem cover_cost (q : unitInterval) (T C : World d) :
    exp (q.val * #(C ∩ T)) * (1-q.val)^#(C ∩ T) ≤ 1 := by
  have h : 1 - q.val ≤ exp (-q.val) := by linarith [add_one_le_exp (-q.val)]
  rw [mul_comm q.val,exp_natCast_mul,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (exp_pos _).le (sub_nonneg.mpr q.2.2))
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
      (by rw [← exp_add,add_neg_cancel,exp_zero]))

theorem low_price (q : unitInterval) (T V S F : World d) (m : ℕ) (hv : V ⊆ T) :
    draw T q (payoff T V S m q F) ≤ 1 := by
  let R := reach F (T \ V)
  rw [patch_draw q T (T \ R)]
  apply upper
  intro A ha
  let X := reach (F ∪ (A \ R)) S
  let C := R ∩ X
  let w := exp (q.val * #(C ∩ T))
  have cost : draw T q (fun B => w * mark (Disjoint B (C ∩ T))) ≤ 1 := by
    rw [dmul]
    exact (congrArg (w*·) (avoids q (inter_subset_right (s₁:=C) (s₂:=T)))).le.trans
      (cover_cost _ _ _)
  refine le_trans ?_ cost
  apply draw_mono
  intro B hb
  let G := patch (T \ R) A B
  by_cases hs : stuck V S m (F ∪ G)
  · have hsh := shut (T:=T) hs.1
    have he : X = reach (F ∪ G) S := by
      apply freeze_reach
      intro i hi
      by_cases hir : i ∈ R
      · have h : i ∉ F ∪ G := fun h => disjoint_left.mp hsh h (mem_inter.mpr ⟨hir,hi⟩)
        simp [h,hir,show i ∉ F from fun h' => h (mem_union_left _ h')]
      have ht := hv (hs.1 hi)
      simp [G,hir,ht]
    have hh : Disjoint B (C ∩ T) := by
      apply disjoint_left.mpr
      intro i hi hi'
      obtain ⟨hir,hix⟩ := mem_inter.mp (mem_inter.mp hi').1
      have hg : i ∈ G := (patch_off (fun hh => (mem_sdiff.mp hh).2 hir)).mpr hi
      exact disjoint_left.mp hsh (mem_union_right _ hg) (mem_inter.mpr ⟨hir,he ▸ hix⟩)
    have hct : C ∩ T = C := inter_eq_left.mpr
      (fun _ hi => hv (hs.1 (he ▸ (mem_inter.mp hi).2)))
    change mark (stuck V S m (F ∪ G)) * _ ≤ _
    rw [mark,ite_eq_left hs,one_mul,mark,ite_eq_left hh,mul_one]
    unfold w; rw [hct]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ q.2.1
    apply Nat.cast_le.mpr
    apply card_le_card
    unfold C; rw [he]
    exact inter_subset_inter (grow sdiff_subset (Subset.refl _)) (Subset.refl _)
  change mark (stuck V S m (F ∪ G)) * _ ≤ _
  rw [mark,ite_eq_right hs,zero_mul]
  exact mul_nonneg (exp_pos _).le (mark_pos _)

theorem high_price (p q : unitInterval) (T V S : World d) (m : ℕ) (a : ℝ)
    (hw : ∀ W ⊆ V, m ≤ #W → a ≤ draw T p (weight T V W q)) (G : World d) :
    a * pr T p (fun F => stuck V S m (F ∪ G)) ≤ draw T p (fun F => payoff T V S m q F G) := by
  let R := fun F => reach (F ∪ G) S ∩ T
  have stab (F : World d) (hf : F ⊆ T) (A : World d) (ha : A ⊆ T)
      (he : ∀ i ∈ R F, i ∈ F ↔ i ∈ A) : reach (A ∪ G) S = reach (F ∪ G) S := by
    apply freeze_reach
    intro i hi
    by_cases h : i ∈ T
    · simp only [mem_union,he i (mem_inter.mpr ⟨hi,h⟩)]
    simp [show i ∉ F from fun h' => h (hf h'),show i ∉ A from fun h' => h (ha h')]
  conv_rhs =>
    rw [resample p T R (fun _ _ => inter_subset_right)
      (fun F hf A ha he => by unfold R;rw [stab F hf A ha he])]
  unfold pr
  rw [← dmul]
  apply draw_mono p
  intro F hf
  by_cases hs : stuck V S m (F ∪ G)
  · rw [mark,ite_eq_left hs,mul_one]
    refine (hw _ hs.1 hs.2).trans ?_
    apply draw_mono p
    intro A ha
    have he := stab F hf _ (patch_sub (S:=R F) hf ha) fun i hi => (patch_on hi).symm
    have hh : stuck V S m (patch (R F) F A ∪ G) := by unfold stuck;rw [he];exact hs
    rw [payoff,mark,ite_eq_left hh,one_mul,he]
    have hm : patch (R F) F A \ reach (F ∪ G) S = A \ reach (F ∪ G) S := by
      ext i; simp only [patch_mem,mem_sdiff,R,mem_inter];tauto
    unfold weight exposed sea
    rw [hm]
  rw [mark,ite_eq_right hs,mul_zero]
  exact lower fun _ _ => pay_nn _ _ _ _ _ _ _

end
end Shore
#print axioms Shore.low_price
#print axioms Shore.high_price
