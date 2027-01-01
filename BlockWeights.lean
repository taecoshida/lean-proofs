module
public import Blocks
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
namespace Blocks
variable {m d k : ℕ}

def uniform (d : ℕ) (_i : Level m k) := (↑((m-d).choose (k-d)) : ℝ)⁻¹

theorem unit_load (hk : d ≤ k) (hm : k ≤ m) (u : Level m d) :
    load (low d) (uniform (k:=k) d) u = 1 := by
  have hp : (0:ℝ) < (m-d).choose (k-d) := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [load,uniform,sum_const,nsmul_eq_mul,degree hk,mul_inv_cancel₀ hp.ne']

theorem total (hk : d ≤ k) (hm : k ≤ m) :
    (k.choose d : ℝ) * (∑ i : Level m k, uniform d i) = m.choose d := by
  have e := sum_congr (s₁:=univ) rfl (fun u _ => unit_load hk hm u)
  unfold load at e
  rw [swap_sum (A:=low d) (fun _ i => uniform d i)] at e
  simpa only [sum_const,nsmul_eq_mul,card_univ,level_card,mul_one,size,← mul_sum] using e

theorem quotient (hk : d < k) (hm : k ≤ m) :
    (((m-(d+1)).choose (k-(d+1)) : ℝ) * (↑((m-d).choose (k-d)) : ℝ)⁻¹) =
      (↑(k-d) : ℝ) / ↑(m-d) := by
  have hp : (0:ℝ) < (m-d).choose (k-d) := by exact_mod_cast Nat.choose_pos (by omega)
  have hv : (0:ℝ) < ↑(m-d) := by exact_mod_cast (by omega : 0 < m-d)
  have e := Nat.add_one_mul_choose_eq (m-(d+1)) (k-(d+1))
  rw [show m-(d+1)+1 = m-d by omega,show k-(d+1)+1 = k-d by omega] at e
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hv.ne',mul_comm,mul_comm (↑(k-d) : ℝ)]
  exact_mod_cast e

theorem packing (hk : d < k) (hm : k ≤ m) :
    Packing (low d) (uniform (m:=m) (k:=k) d) (k.choose d) (↑(k-d) / (↑(m-d) : ℝ)) := by
  refine ⟨size,fun _ => by unfold uniform; positivity,
    fun u => (unit_load hk.le hm u).le,?_,by positivity⟩
  intro u v hne
  simp only [uniform,sum_const,nsmul_eq_mul]
  rw [← quotient hk hm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast codegree hk u v hne) (by positivity)

#print axioms total
#print axioms packing
end Blocks
end
end Nibble
