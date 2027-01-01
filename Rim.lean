module
public import SurfaceTail
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

open Real
variable {i m L : ℕ} {a b c : ℝ}

def fringe (S B A : World d) := reach (A ∩ B) S \ B
def slow (S B : World d) (m : ℕ) (a b : ℝ) (A : World d) :=
  m ≤ #(reach (A ∩ B) S) ∧ a * #(fringe S B A) ≤ b

theorem base (hp : p.val < 1) : exp (-(1/(1-p.val))) ≤ 1-p.val := by
  have h := sub_pos.mpr hp
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(1-p.val))) h.le
  rw [mul_add,mul_one_div_cancel (ne_of_gt h)] at he
  linarith

theorem shell (hs : S ⊆ box x i) (A : World d) :
    reach (A ∩ box x i) S ⊆ box x (i+1) := by
  intro y hy
  cases reached.mp hy with
  | start h => exact box_mem.mpr fun j => (box_mem.mp (hs h) j).trans (by omega)
  | move _ ha he => exact box_mem.mpr (concat (near_step he)
      (box_mem.mp (mem_inter.mp ha).2) (by omega))

theorem block_price (hp : exp (-a) ≤ 1-p.val)
    (hv : V ⊆ T) (h : reach (A ∩ B) S ⊆ V) (hs : slow S B m a b A) :
    exp (-b) ≤ pr T p (fun F => stuck V S m (patch B A F)) := by
  have hh : fringe S B A ⊆ T := sdiff_subset.trans (h.trans hv)
  refine le_trans (b:=pr T p (fun F => Disjoint F (fringe S B A))) ?_ ?_
  · rw [avoids p hh]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hp _)
    rw [← exp_natCast_mul,exp_le_exp]
    linarith [hs.2]
  apply pm
  intro F _ hf
  have he : reach (patch B A F) S = reach (A ∩ B) S := by
    apply freeze_reach
    intro i hi
    by_cases hb : i ∈ B
    · simp [hb]
    have hn : i ∉ F := fun hh => disjoint_left.mp hf hh (mem_sdiff.mpr ⟨hi,hb⟩)
    simp [hn,hb]
  unfold stuck;rw [he]; exact ⟨h,hs.1⟩

theorem price (hp : exp (-a) ≤ 1-p.val) (hv : V ⊆ T)
    (h : ∀ A : World d, reach (A ∩ B) S ⊆ V) (m : ℕ) (b : ℝ) :
    exp (-b) * pr T p (slow S B m a b) ≤ pr T p (stuck V S m) := by
  unfold pr
  conv_rhs => rw [patch_draw p T B]
  rw [← dmul]
  apply draw_mono
  intro A _
  by_cases hs : slow S B m a b A
  · rw [mark,ite_eq_left hs,mul_one]
    exact block_price hp hv (h A) hs
  rw [mark,ite_eq_right hs,mul_zero]
  exact nn p T (fun F => stuck V S m (patch B A F))

theorem rim_tail (hh : surface d p c L r) (hp : exp (-a) ≤ 1-p.val)
    (hn : 1 ≤ n) (hv : largeRoom T V r)
    (hs : S ⊆ box x i) (hl : box x (i+1) ⊆ V) :
    pr T p (slow S (box x i) ((L*n)^d) a (c/2*(n^(d-1):ℕ))) ≤ exp (-(c/2*(n^(d-1):ℕ))) := by
  have he := (price hp (pad_self.trans (pad_self.trans hv))
    (fun A => (shell hs A).trans hl) ((L*n)^d) (c/2*(n^(d-1):ℕ))).trans (hh T V S n hn hv)
  apply le_of_mul_le_mul_left _ (exp_pos (-(c/2*(n^(d-1):ℕ))))
  rw [← exp_add]
  exact he.trans_eq (by congr 1;ring)

end
end Shore
#print axioms Shore.rim_tail
