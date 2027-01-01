module
public import Trials
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

variable (p)
theorem apart_draw (f : World d → ℝ) (h : Disjoint A B) :
    draw (A ∪ B) p f = draw A p (fun a => draw B p (fun b => f (a ∪ b))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | insert i A hi ih =>
    obtain ⟨hb,h⟩ := disjoint_insert_left.mp h
    rw [insert_union,step p _ (by simp [hi,hb]),step p _ hi,ih _ h,ih _ h]
    simp only [insert_union]
theorem cut_draw (f : World d → ℝ) (h : A ⊆ T) :
    draw T p f = draw A p (fun a => draw (T \ A) p (fun b => f (a ∪ b))) := by
  rw [← apart_draw p _ disjoint_sdiff_self_right,union_sdiff_of_subset h]

theorem proj (f : World d → ℝ) (A T : World d) :
    draw T p (fun a => f (a ∩ A)) = draw (T ∩ A) p f := by
  rw [cut_draw p _ (inter_subset_left (s₁:=T) (s₂:=A))]
  refine draw_eq p fun a ha => ?_
  rw [← constant p (T \ (T ∩ A)) (f a)]
  refine draw_eq p fun b hb => ?_
  congr 1
  ext i
  have h1 := @ha i
  have h2 := @hb i
  simp only [mem_inter,mem_sdiff,mem_union] at *
  tauto

theorem fixed_part (P : World d → Prop) (h : A ⊆ T)
    (hp : ∀ a, P a ↔ P (a ∩ A)) : pr T p P = pr A p P := by
  unfold pr
  rw [← inter_eq_right.mpr h,← proj p]
  exact draw_eq p fun a _ => congrArg mark (propext (hp a))

def mix (p q : unitInterval) : unitInterval :=
  ⟨1-(1-p.val)*(1-q.val),by
    have a := p.2.1;have b := p.2.2;have c := q.2.1;have e := q.2.2
    constructor <;> nlinarith⟩

theorem merged (q : unitInterval) (T : World d) (f : World d → ℝ) :
    draw T (mix p q) f = draw T p (fun A => draw T q (fun B => f (A ∪ B))) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert i T hi ih =>
    rw [step _ _ hi,step p _ hi,ih,ih]
    simp only [step q _ hi,insert_union,union_insert,insert_idem,dadd,dmul,mix]
    ring

theorem sure (P : World d → Prop) (h : ∀ a ⊆ T, P a) : pr T p P = 1 := by
  exact (draw_eq p (g:=fun _ => 1) fun a ha => by simp [mark,h a ha]).trans (constant p T 1)

theorem all_on (T : World d) : pr T p (fun a => T ⊆ a) = p.val^#T := by
  unfold pr draw
  rw [sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp [wt,mark]
  intro a ha h
  simp [mark,show ¬T ⊆ a from fun he => h (Subset.antisymm (mem_powerset.mp ha) he)]

theorem all_off (T : World d) : pr T p (fun a => a = ∅) = (1-p.val)^#T := by
  unfold pr draw
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [wt,mark]
  intro a _ h; simp [mark,h]

theorem avoids (h : S ⊆ T) : pr T p (fun a => Disjoint a S) = (1-p.val)^#S := by
  rw [← all_off p S,← inter_eq_right.mpr h,pr,pr,← proj p]
  refine draw_eq p fun a ha => ?_
  simp [disjoint_iff_inter_eq_empty,inter_eq_right.mpr h]

theorem harris (P Q : World d → Prop) (hp : ∀ ⦃a b⦄, a ⊆ b → P b → P a)
    (hq : ∀ ⦃a b⦄, a ⊆ b → Q b → Q a) (T : World d) :
    pr T p P * pr T p Q ≤ pr T p (fun a => P a ∧ Q a) := by
  induction T using Finset.induction_on generalizing P Q with
  | empty => by_cases a : P ∅ <;> by_cases b : Q ∅ <;> simp [pr,mark,a,b]
  | insert i T hi ih =>
    have h₁ := ih P Q hp hq
    have h₂ := ih (fun a => P (insert i a)) (fun a => Q (insert i a))
      (fun _ _ h => hp (insert_subset_insert i h)) (fun _ _ h => hq (insert_subset_insert i h))
    have h₃ := pm (T:=T) p (P:=fun a => P (insert i a)) fun a _ => hp (subset_insert i a)
    have h₄ := pm (T:=T) p (P:=fun a => Q (insert i a)) fun a _ => hq (subset_insert i a)
    have hh := mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
      (mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄))
    have hu := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr p.2.2))
      (mul_le_mul_of_nonneg_left h₂ p.2.1)
    unfold pr at *
    rw [step p _ hi,step p _ hi,step p _ hi]
    linarith only [hh,hu]

end
end Shore
#print axioms Shore.harris
#print axioms Shore.merged
