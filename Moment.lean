module
public import Ocean
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real
theorem average (p : unitInterval) (h : S ⊆ T) :
    draw T p (fun A => (#(A ∩ S) : ℝ)) = (#S:ℝ) * p.val := by
  have aux (A : World d) : (#(A ∩ S) : ℝ) = ∑ i ∈ S, mark (i ∈ A) := by
    have eq : A ∩ S = S.filter (fun i => i ∈ A) := by ext;simp [and_comm]
    rw [eq,← sum_boole]
    exact sum_congr rfl fun _ _ => by simp [mark]
  simp only [aux]
  rw [dsum p S (fun i A => mark (i ∈ A))]
  have he (i) (hi : i ∈ S) : draw T p (fun A => mark (i ∈ A)) = p.val := by
    simpa [pr] using prob_cube p (singleton_subset_iff.mpr (h hi))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem tangent (p : unitInterval) (T : World d) (f : World d → ℝ) {b : ℝ}
    (h : b ≤ draw T p f) : exp b ≤ draw T p (fun A => exp (f A)) := by
  refine le_trans (b:=draw T p (fun A => exp b * (f A - b + 1))) ?_ ?_
  · rw [dmul,dadd,dsub,constant,constant]
    exact le_mul_of_one_le_right (exp_pos b).le (by linarith)
  apply draw_mono
  intro A _
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (f A-b)) (exp_pos b).le).trans_eq ?_
  rw [← exp_add,add_sub_cancel]

def exposed (T V W F : World d) := sea T V W F ∩ W
def weight (T V W : World d) (q : unitInterval) (F : World d) :=
  exp (q.val * #(exposed T V W F))

theorem rising (T V W : World d) (q : unitInterval) : Monotone (weight T V W q) := by
  intro A B h
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (grow (sdiff_subset_sdiff h (Subset.refl _)) (Subset.refl _))
      (Subset.refl _)))) q.2.1

theorem touched (T V W F A : World d) : #(A ∩ coast T V W F) ≤
    #(exposed T V W (F ∪ A)) * (d*2) := by
  refine le_trans ?_ (degree _)
  apply card_le_card
  intro i hi
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  obtain ⟨hc,hw⟩ := mem_inter.mp hb
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hc
  obtain ⟨j,hj,he⟩ := adjacent.mp hw
  have hh : i ∈ sea T V W (F ∪ A) :=
    grow (sdiff_subset_sdiff subset_union_left (Subset.refl _)) (Subset.refl _) hr
  exact adjacent.mpr ⟨j,mem_inter.mpr ⟨push hh (mem_sdiff.mpr ⟨mem_union_right _ ha,hn⟩)
    (rev he),hj⟩,he⟩

def speed (d : ℕ) (q : unitInterval) := q.val*q.val/((d*2:ℕ):ℝ)
theorem moment (hd : 1 ≤ d) (hv : W ⊆ V) (hr : largeRoom T V r)
    (q : unitInterval) (F : World d) (t : ℕ) :
    exp (speed d q * t) * thick T V W t F ≤
    draw T q (fun A => weight T V W q (F ∪ A)) := by
  have ht : coast T V W F ⊆ T := by
    intro i hi
    obtain ⟨j,hj,he⟩ := adjacent.mp (mem_inter.mp hi).2
    exact room_edge hr (adjacent.mpr ⟨j,hv hj,he⟩)
  by_cases h : t ≤ #(coast T V W F)
  · rw [thick,mark,ite_eq_left h,mul_one]
    let a := q.val/((d*2:ℕ):ℝ)
    have ha : 0 ≤ a := div_nonneg q.2.1 (by positivity)
    apply tangent
    refine le_trans (b:=draw T q fun A => a * (#(A ∩ coast T V W F):ℝ)) ?_ ?_
    · rw [dmul,average q ht]
      refine le_trans (b:=a * (t * q.val)) (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) q.2.1) ha)
      unfold a speed
      ring
    apply draw_mono
    intro A _
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (touched T V W F A)) ha).trans ?_
    rw [Nat.cast_mul]
    have hd' : 0 < ((d*2:ℕ):ℝ) := by positivity
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hd']
    exact le_of_eq (by ring)
  rw [thick,mark,ite_eq_right h,mul_zero]
  exact lower fun _ _ => (exp_pos _).le

theorem at_sea (hd : 2 ≤ d) (hp : p.val < 1) (ht : 0 < theta d p)
    (hq : 0 < q.val) :
    ∃ r L : ℕ, 1 ≤ L ∧ ∀ (T V W : World d) (n : ℕ), 1 ≤ n → (L*n)^d ≤ #W →
      W ⊆ V → largeRoom T V r →
      exp (speed d q / 2 * (n^(d-1):ℕ)) ≤ draw T (mix (budget d p q) q) (weight T V W q) := by
  have hh : 0 < speed d q := by unfold speed;positivity
  obtain ⟨r,L,hL,h⟩ := access hd hp ht hq (exp_pos (-(speed d q/2))).le
    (exp_lt_one_iff.mpr (by linarith))
  refine ⟨r,L,hL,fun T V W n hn hw hv hr => ?_⟩
  rw [merged]
  let t := n^(d-1)
  have he := mul_le_mul_of_nonneg_left (h T V W n hn hw hv hr) (exp_pos (speed d q*t)).le
  rw [← exp_natCast_mul,← exp_add,← dmul] at he
  refine le_trans (le_of_eq ?_) (he.trans (draw_mono _ fun F _ => moment (by omega) hv hr q F t))
  unfold t;congr 1;ring

end
end Shore
#print axioms Shore.at_sea
