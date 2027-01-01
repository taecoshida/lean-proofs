module
public import Midpoint
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def send (K U B A : World d) := (reach (A ∩ U) B ∩ (A ∩ U)) ∩ nearSet K
def demand (K U B A : World d) := reach (A ∩ U) B ∩ K
def ready (W K U B A H : World d) :=
  left W U B A ∧ (¬Disjoint B K ∨ ¬Disjoint H (send K U B A))

theorem covers (h : Disjoint B K) :
    demand K U B A ⊆ nearSet (send K U B A) := by
  intro y hy
  obtain ⟨hr,hk⟩ := mem_inter.mp hy
  cases reached.mp hr with
  | start hm => exact (disjoint_left.mp h hm hk).elim
  | move hm ha he => exact adjacent.mpr ⟨_,mem_inter.mpr ⟨mem_inter.mpr ⟨reached.mpr hm,ha⟩,
      adjacent.mpr ⟨_,hk,rev he⟩⟩,he⟩

theorem fail_cost (p : unitInterval) (B T W U : World d) :
    pr T p (fun A => ¬right (rest T W U) U B A) =
    draw T p (fun A => (1-p.val)^#(demand (rest T W U) U B A)) := by
  unfold pr
  rw [patch_draw p T U]
  apply draw_eq p
  intro A _
  have hm : demand (rest T W U) U B A ⊆ T :=
    fun i hi => (resting.mp (mem_inter.mp hi).2).1
  rw [← avoids p hm]
  apply pe p
  intro F _
  have hh : patch U A F ∩ U = A ∩ U := by ext i; simp; tauto
  rw [disjoint_left]
  simp only [right,hh]
  constructor
  · intro h i hi hj
    obtain ⟨hr,hk⟩ := mem_inter.mp hj
    exact h ⟨_,hr,hk,(patch_off (resting.mp hk).2.2).mpr hi⟩
  rintro h ⟨i,hi,hk,hj⟩
  exact h ((patch_off (resting.mp hk).2.2).mp hj) (mem_inter.mpr ⟨hi,hk⟩)

theorem lower {f : World d → ℝ} {a : ℝ} (h : ∀ A ⊆ T, a ≤ f A) :
    a ≤ draw T p f := (constant p T a).symm.le.trans (draw_mono p h)
theorem upper {f : World d → ℝ} {a : ℝ} (h : ∀ A ⊆ T, f A ≤ a) :
    draw T p f ≤ a := (draw_mono p h).trans_eq (constant p T a)
theorem dsub (p : unitInterval) (f g : World d → ℝ) :
    draw T p (fun a => f a - g a) = draw T p f - draw T p g := by
  simp only [draw,mul_sub,sum_sub_distrib]

def toll (d n : ℕ) (p : unitInterval) := ((1-p.val)^(n*(d*2)))⁻¹
theorem toll_pos (d n : ℕ) (hp : p.val < 1) : 0 < toll d n p :=
  inv_pos.mpr (pow_pos (sub_pos.mpr hp) _)

theorem thinning (hp : p.val < 1) (q : unitInterval) (hu : U ⊆ T)
    (n : ℕ) (W K B A : World d) :
    1 - mark (¬left W U B A) - (1-q.val)^n - toll d n p * (1-p.val)^#(demand K U B A) ≤
      pr T q (ready W K U B A) := by
  have ht := mul_nonneg (toll_pos d n hp).le
    (pow_nonneg (sub_nonneg.mpr p.2.2) #(demand K U B A))
  have hq := pow_nonneg (sub_nonneg.mpr q.2.2) n
  by_cases hl : left W U B A
  · simp only [mark,hl,not_true_eq_false,ite_false,sub_zero]
    by_cases hb : Disjoint B K
    · have hs : send K U B A ⊆ T := fun _ h =>
        hu (mem_inter.mp (mem_inter.mp (mem_inter.mp h).1).2).2
      by_cases hn : n ≤ #(send K U B A)
      · have he := pow_le_pow_of_le_one (sub_nonneg.mpr q.2.2)
          (sub_le_self 1 q.2.1) hn
        rw [← avoids q hs] at he
        refine le_trans (b:=pr T q (fun H => ¬Disjoint H (send K U B A))) ?_
          (pm q fun _ _ h => ⟨hl,Or.inr h⟩)
        rw [comp]
        linarith
      have he := (card_le_card (covers (A:=A) (U:=U) hb)).trans
        ((degree _).trans (Nat.mul_le_mul_right _ (le_of_not_ge hn)))
      have hh : 1 ≤ toll d n p * (1-p.val)^#(demand K U B A) := by
        rw [toll,le_inv_mul_iff₀ (pow_pos (sub_pos.mpr hp) _),mul_one]
        exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) he
      exact le_trans (by linarith) (nn q T _)
    rw [sure q _ (fun _ _ => ⟨hl,Or.inl hb⟩)]
    linarith
  simp only [mark,hl,not_false_eq_true,ite_true]
  exact le_trans (by linarith) (nn q T _)

theorem enough {e : ℝ} (hp : p.val < 1) (q : unitInterval) (hu : U ⊆ T)
    (n : ℕ) (hl : rare T p e (left W U B)) (hr : rare T p e (right (rest T W U) U B)) :
    1 - e - (1-q.val)^n - toll d n p * e ≤
      draw T p (fun A => pr T q (ready W (rest T W U) U B A)) := by
  refine le_trans ?_ (draw_mono p fun A _ => thinning hp q hu n W (rest T W U) B A)
  rw [dsub,dsub,dsub,constant,constant,dmul,← fail_cost]
  exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl hl) le_rfl)
    (mul_le_mul_of_nonneg_left hr (toll_pos d n hp).le)

end
end Shore
#print axioms Shore.enough
