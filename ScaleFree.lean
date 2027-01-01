module
public import MassStep
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

variable (p : unitInterval)
def factor (d : ℕ) := (577:ℝ)^d * 577^d
def cut (d : ℕ) := 2 * 192^(2*d+4) * factor d
def toll (d : ℕ) := cut d * 35^d

theorem toll_pos (d : ℕ) : 0 < toll d := by unfold toll cut factor; positivity

theorem contract (hd : 2 ≤ d) {m : ℕ} (B : Block d t) (ht : 1 ≤ t)
    {v : ℝ} (hv : massLE p B v) (hc : cut d * v ≤ 1) (hm : fee d t * v ≤ (m:ℝ)+1) :
    ∃ u : ℕ, 1 ≤ u ∧ ∃ A : Block d u, trigger p A := by
  induction m generalizing t v with
  | zero =>
    refine ⟨t,ht,B,fun x => ?_⟩
    have he : fail B x ⊆ fail (wideBlock B) x := fun _ h he => h (he x (selfIn x _))
    have hf := (measureReal_mono he (measure_ne_top _ _)).trans (hv x)
    exact (mul_le_mul_of_nonneg_left hf (fee_pos d ht).le).trans (by simpa using hm)
  | succ m ih =>
    have hn : 0 ≤ v := measureReal_nonneg.trans (hv 0)
    have hf := fee_pos d ht
    have hp : 1 ≤ (192:ℝ)^(2*d+4) := one_le_pow₀ (by norm_num)
    have hq : 0 ≤ factor d := by unfold factor; positivity
    have hc' : factor d * v ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) hc
      unfold cut
      exact le_mul_of_one_le_left hq (by linarith)
    have hs : factor d * (v*v) ≤ v := by
      rw [← mul_assoc]; exact mul_le_of_le_one_left hn hc'
    refine ih (advance B hd ht) (by omega) (mass_square p B hd ht hv)
      ((mul_le_mul_of_nonneg_left hs (by unfold cut; positivity)).trans hc) ?_
    change fee d (64*(3*t)) * (factor d * (v*v)) ≤ _
    have he : fee d (64*(3*t)) * (factor d * (v*v)) = (fee d t * v) * (cut d * v) / 2 := by
      unfold fee cut
      rw [show 64*(3*t) = 192*t by omega,Nat.cast_mul,mul_pow]
      push_cast
      ring
    rw [he]
    have hx := mul_le_of_le_one_right (mul_nonneg hf.le hn) hc
    push_cast at hm
    linarith [Nat.cast_nonneg (α:=ℝ) m]

def positiveGap (d : ℕ) (p : unitInterval) :=
  ∃ a : ℝ, 0 < a ∧ (∀ r, 1 ≤ r → onBox d r p a) ∧
    ∀ S : Finset (Site d), S.Nonempty → a ≤ gap S p

theorem scale_free (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hr : 2 ≤ r) (h : toll d * testProbability d r p ≤ 1) :
    0 < theta d p ∧ positiveGap d p := by
  let v := (35:ℝ)^d * testProbability d r p
  obtain ⟨m,hm⟩ := exists_nat_gt (fee d (17*r) * v)
  have hc : cut d * v ≤ 1 := by rwa [show cut d * v = toll d * testProbability d r p by
    unfold v toll;ring]
  obtain ⟨u,hu,A,hA⟩ := contract p hd (m:=m) _ (by omega) (mass_start p hr) hc
    (show fee d (17*r) * v ≤ (m:ℝ)+1 by linarith)
  exact ⟨percolates p A hd hu hp hp' hA,finite_scale_gap p A hd hu hp hp' hA⟩
end
end Renormalization
#print axioms Renormalization.scale_free
