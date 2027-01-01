module
public import Advance
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def earns (T W U D : World d) (t : ℕ) (A H Z : World d) :=
  mark (t ≤ tally W (front T W U D A H Z))
def odds (T W U D : World d) (p q : unitInterval) (t : ℕ) :=
  draw T p fun A => draw T q fun H => draw T q (earns T W U D t A H)

theorem rotate (T : World d) (p q : unitInterval) (f : World d → World d → World d → ℝ) :
    (draw T p fun a => draw T q fun h => draw T q (f a h)) =
    draw T q fun z => draw T p fun a => draw T q fun h => f a h z := by
  simp_rw [swap q T q (f _)]
  exact swap p T q (fun a z => draw T q fun h => f a h z)

theorem on_win {b : ℝ} (hu : U ⊆ T) (hl : linked B) (hb : B ⊆ T \ W)
    (hd : Disjoint B D) (hz : B ⊆ Z)
    (ih : ∀ A H, ready W (rest T W U) U B A H →
      b ≤ odds T W (U \ used U B A) (D ∪ B) p q t) :
    b * (draw T p fun A => pr T q (ready W (rest T W U) U B A)) ≤
    draw T q fun f => draw T p fun a => draw T q fun h =>
      earns T W U D t a h (patch B Z f) := by
  rw [← rotate T p q (fun a h f => earns T W U D t a h (patch B Z f)),← dmul]
  have hm (a : World d) (_ : a ⊆ T) : used U B a ⊆ T := inter_subset_right.trans hu
  have he (a : World d) (_ : a ⊆ T) (f) (_ : f ⊆ T)
      (h : ∀ i ∈ used U B a, i ∈ a ↔ i ∈ f) : used U B f = used U B a := by
    unfold used; rw [predictable h]
  conv_rhs => rw [resample p T (used U B) hm he]
  apply draw_mono p
  intro A _
  unfold pr
  rw [← dmul]
  let g := fun a h => draw T q fun f => earns T W U D t (patch (used U B A) A a) h (patch B Z f)
  change _ ≤ draw T p (fun a => draw T q (g a))
  rw [swap p T q g]
  -- Integrate over the old transmitting sites, then replace the rest.
  conv_rhs => rw [patch_draw q T (used U B A)]
  apply draw_mono q
  intro H _
  rw [swap q T p (fun h a => g a (patch (used U B A) H h))]
  by_cases hg : ready W (rest T W U) U B A H
  · rw [mark,ite_eq_left hg,mul_one]
    refine (ih A H hg).trans ?_
    apply draw_mono p
    intro a _
    apply draw_mono q
    intro h _
    apply draw_mono q
    intro f _
    exact mark_le fun h' => h'.trans (tally_le (progress hl hb hd hz hg a h f))
  rw [mark,ite_eq_right hg,mul_zero]
  exact lower fun _ _ => lower fun _ _ => lower fun _ _ => mark_pos _

theorem on_loss (Z : World d) :
    odds T W U (D ∪ B) p q t ≤
    draw T q fun f => draw T p fun a => draw T q fun h =>
      earns T W U D t a h (patch B Z f) := by
  unfold odds
  rw [rotate]
  exact draw_mono q fun f _ => draw_mono p fun _ _ => draw_mono q fun _ _ =>
    mark_le fun h => h.trans (tally_le (idle Z f))

theorem wager {a b c : ℝ} (hac : a ≤ c) (hb : b ≤ pr T q (fun Z => B ⊆ Z))
    (loss : a ≤ odds T W U (D ∪ B) p q t)
    (win : ∀ Z : World d, B ⊆ Z → c ≤
      draw T q fun f => draw T p fun A => draw T q fun H =>
        earns T W U D t A H (patch B Z f)) :
    a + (c-a)*b ≤ odds T W U D p q t := by
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hac)) a) ?_
  unfold odds pr
  rw [rotate]
  conv_rhs => rw [patch_draw q T B]
  rw [← dmul]
  refine le_trans (b:=draw T q (fun Z => a + (c-a) * mark (B ⊆ Z))) ?_ ?_
  · rw [dadd,constant]
  apply draw_mono q
  intro Z _
  by_cases h : B ⊆ Z
  · simpa [mark,h] using win Z h
  simpa [mark,h] using loss.trans (on_loss Z)

theorem free (h : t ≤ count T W U) : odds T W U D p q t = 1 := by
  have hh (A H Z : World d) : earns T W U D t A H Z = 1 :=
    ite_eq_left (h.trans (tally_base _ _ _ _ _ _ _))
  unfold odds
  simp [funext (hh _ _)]

end
end Shore
#print axioms Shore.wager
#print axioms Shore.on_win
