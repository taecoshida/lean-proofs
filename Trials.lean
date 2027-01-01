module
public import FiniteCrossing
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}
abbrev World (d : ℕ) := Finset (Site d)
def wt (T : World d) (p : unitInterval) (A : World d) :=
  (p:ℝ)^#A * (1-(p:ℝ))^#(T \ A)
def draw (T : World d) (p : unitInterval) (f : World d → ℝ) :=
  ∑ A ∈ T.powerset, wt T p A * f A
def pr (T : World d) (p : unitInterval) (P : World d → Prop) :=
  draw T p (fun A => mark (P A))
variable (p) (f g : World d → ℝ)
theorem wt_nn (T A : World d) : 0 ≤ wt T p A :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
theorem draw_mono {f g : World d → ℝ} (h : ∀ A ⊆ T, f A ≤ g A) :
    draw T p f ≤ draw T p g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a (mem_powerset.mp ha)) (wt_nn p _ _)
theorem draw_eq {f g : World d → ℝ} (h : ∀ A ⊆ T, f A = g A) :
    draw T p f = draw T p g :=
  sum_congr rfl fun a ha => congrArg _ (h a (mem_powerset.mp ha))
@[simp] theorem draw_nil : draw ∅ p f = f ∅ := by simp [draw,wt]
theorem step (h : x ∉ T) :
    draw (insert x T) p f = (1-p.val)*draw T p f + p.val*draw T p (fun A => f (insert x A)) := by
  have sep : Disjoint T.powerset (T.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,_,rfl⟩ := mem_image.mp hb
    exact h (mem_powerset.mp ha (mem_insert_self _ _))
  have inj : Set.InjOn (insert x) (↑T.powerset : Set (World d)) := by
    intro A ha B hb he
    have he' := congrArg (fun a : World d => a.erase x) he
    simpa [show x ∉ A from fun h' => h (mem_powerset.mp ha h'),
      show x ∉ B from fun h' => h (mem_powerset.mp hb h')] using he'
  unfold draw wt
  rw [powerset_insert,sum_union sep,sum_image inj,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    have hn : x ∉ a := fun hx => h (mem_powerset.mp ha hx)
    rw [show insert x T \ a = insert x (T \ a) by ext y;by_cases e : y=x <;> simp [e,hn],
      card_insert_of_notMem (by simp [h]),pow_succ]
    ring
  refine sum_congr rfl fun a ha => ?_
  have hn : x ∉ a := fun hx => h (mem_powerset.mp ha hx)
  rw [show insert x T \ insert x a = T \ a by ext y;by_cases e : y=x <;> simp [e,h],
    card_insert_of_notMem hn,pow_succ]
  ring

@[simp] theorem constant (T : World d) (a : ℝ) : draw T p (fun _ => a) = a := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [step p _ hx,ih];ring
theorem dadd : draw T p (fun a => f a + g a) = draw T p f + draw T p g := by
  simp only [draw,mul_add,sum_add_distrib]
theorem dmul (a : ℝ) : draw T p (fun b => a*f b) = a * draw T p f := by
  simp only [draw,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem swap (V : World d) (q : unitInterval) (f : World d → World d → ℝ) :
    draw T p (fun A => draw V q (f A)) = draw V q (fun B => draw T p (fun A => f A B)) := by
  simp only [draw,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem dsum {ι : Type} (J : Finset ι) (h : ι → World d → ℝ) :
    draw T p (fun A => ∑ j ∈ J, h j A) = ∑ j ∈ J, draw T p (h j) := by
  simp only [draw,mul_sum];rw [sum_comm]

theorem mark_le {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · simp [mark,hp,h hp]
  simpa [mark,hp] using mark_pos Q
theorem pm {P Q : World d → Prop} (h : ∀ A ⊆ T, P A → Q A) : pr T p P ≤ pr T p Q :=
  draw_mono p fun A hA => mark_le (h A hA)
theorem pe {P Q : World d → Prop} (h : ∀ A ⊆ T, P A ↔ Q A) : pr T p P = pr T p Q :=
  draw_eq p fun A hA => congrArg mark (propext (h A hA))
theorem nn (T : World d) (P : World d → Prop) : 0 ≤ pr T p P :=
  (constant p T 0).symm.le.trans (draw_mono p fun _ _ => mark_pos _)
theorem one (T : World d) (P : World d → Prop) : pr T p P ≤ 1 :=
  (draw_mono p (f:=fun A => mark (P A)) (g:=fun _ => 1) fun A _ => by
    rcases mark_bit (P A) with h|h <;> simp [h]).trans_eq (constant p T 1)
theorem comp (T : World d) (P : World d → Prop) :
    pr T p (fun A => ¬P A) = 1 - pr T p P := by
  apply eq_sub_iff_add_eq.mpr
  unfold pr
  rw [← dadd,← constant p T 1]
  exact draw_eq p fun A _ => by by_cases h : P A <;> simp [mark,h]

end
end Shore
#print axioms Shore.step
