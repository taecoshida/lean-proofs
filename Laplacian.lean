module
public import Torsion
@[expose] public section


/-! The full simplex Laplacian on integral chains, including the
augmentation. Non-diagonal terms cancel in opposite pairs. -/
open Finset HomotopyTypes
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

def up (z : Finset V → ℤ) (G : Finset V) :=
  ∑ w ∈ G, incidence w (G.erase w) * z (G.erase w)

theorem offdiag (G : Finset V) {w v : V} (hw : w ∈ G) (hv : v ∉ G) :
    incidence v G * incidence w (insert v (G.erase w)) =
      -(incidence w (G.erase w) * incidence v (G.erase w)) := by
  have hn : v ≠ w := by rintro rfl; contradiction
  have he : incidence v G = (if w < v then -1 else 1) * incidence v (G.erase w) := by
    simpa [insert_erase hw] using incidence_insert (w:=v) (notMem_erase w G)
  rw [he,incidence_insert (by simp [hv])]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring

theorem simplex_laplacian (z : Finset V → ℤ) (G : Finset V) :
    boundary (up z) G + up (boundary z) G = (Fintype.card V:ℤ) * z G := by
  let e (v w : V) := incidence w (G.erase w) * incidence v (G.erase w) *
    z (insert v (G.erase w))
  have ha (v : V) (hv : v ∈ Gᶜ) :
      incidence v G * up z (insert v G) = z G - ∑ w ∈ G, e v w := by
    have hn := mem_compl.mp hv
    rw [up,sum_insert hn,erase_insert hn,mul_add,← mul_assoc,incidence_sq,one_mul,mul_sum,
      sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    refine sum_congr rfl (fun w hw => ?_)
    have hne : w ≠ v := by rintro rfl; contradiction
    rw [erase_insert_of_ne hne.symm,← mul_assoc,offdiag G hw hn,neg_mul]
  have hb (w : V) (hw : w ∈ G) :
      incidence w (G.erase w) * boundary z (G.erase w) = z G + ∑ v ∈ Gᶜ, e v w := by
    have he : (G.erase w)ᶜ = insert w Gᶜ := by ext x; simp
    rw [boundary_apply,he,sum_insert (by simp [hw]),mul_add,← mul_assoc,incidence_sq,one_mul,
      insert_erase hw,mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    unfold e
    rw [← mul_assoc]
  conv_lhs => rhs; unfold up
  rw [boundary_apply,sum_congr rfl ha,sum_congr rfl hb,sum_sub_distrib,
    sum_add_distrib,sum_comm (s:=G),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hc : ((Gᶜ.card:ℤ) + G.card) = Fintype.card V := by exact_mod_cast card_compl_add_card G
  linear_combination hc * z G

theorem boundary_up_cycle {z : Finset V → ℤ} (hz : boundary z = 0) (G : Finset V) :
    boundary (up z) G = (Fintype.card V:ℤ) * z G := by
  simpa [hz,up] using simplex_laplacian z G
end
end Kalai
#print axioms Kalai.simplex_laplacian
