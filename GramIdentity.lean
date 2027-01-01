module
public import Coordinates
@[expose] public section

/-! The Gram matrix has only the two possible eigenvalues 1 and n.
Derive its quadratic identity directly over the integers. -/
open Finset HomotopyTypes Matrix
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {d : ℕ}

theorem incident_value (G : Row V d) {v : V} (hv : v ∈ G.valᶜ) :
    A V d G ⟨insert v G.val,extend_col G hv⟩ = incidence v G.val := by
  have hn := mem_compl.mp hv
  change boundary (cell (insert v G.val)) G.val = _
  rw [boundary_cell_apply,sum_eq_single_of_mem v (mem_insert_self _ _),
    erase_insert hn,ite_eq_left rfl]
  intro u hu hne
  exact ite_eq_right (fun e => hne ((erase_inj _ hu).mp (e.trans (erase_insert hn).symm)))

theorem gram_diag (G : Row V d) : M V d G G = ((Fintype.card V - d : ℕ):ℤ) := by
  change (∑ F, A V d G F * A V d G F) = _
  rw [contract G (fun F => A V d G F)]
  suffices he : ∀ v ∈ G.valᶜ, incidence v G.val *
      (if h : insert v G.val ∈ tops V d then A V d G ⟨_,h⟩ else 0) = 1 by
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,card_compl,row_size]
  intro v hv
  rw [dite_eq_left (extend_col G hv),incident_value G hv,incidence_sq]

theorem nonroot_column (G : Row V d) (F : Col V d) (hf : ⊥ ∉ F.val) :
    (M V d * A V d) G F = Fintype.card V * A V d G F := by
  have hz : ∀ H, boundary (cell F.val) H ≠ 0 → H ∈ rows V d := by
    intro H hh
    rw [boundary_cell_apply] at hh
    obtain ⟨v,hv,he⟩ := exists_ne_zero_of_sum_ne_zero hh
    have e : F.val.erase v = H := by by_contra hn; exact he (ite_eq_right hn)
    rw [← e,row_iff,card_erase_of_mem hv,col_iff.mp F.property]
    exact ⟨fun hc => hf (mem_of_mem_erase hc),by omega⟩
  exact (gram_act G _ hz).trans (boundary_up_cycle (boundary_boundary _) _)

def rootCol (H : Row V d) : Col V d :=
  ⟨insert ⊥ H.val, extend_col H (mem_compl.mpr (root_missing H))⟩

theorem root_column (G H : Row V d) :
    A V d G (rootCol H) = if G = H then 1 else 0 := by
  change boundary (cell (insert ⊥ H.val)) G.val = _
  rw [boundary_cell_apply,sum_eq_single_of_mem ⊥ (mem_insert_self _ _),
    erase_insert (root_missing H),incidence_bot]
  · simp [eq_comm]
  · intro v _ hn
    refine ite_eq_right (fun e => root_missing G ?_)
    rw [← e]
    exact mem_erase.mpr ⟨Ne.symm hn,mem_insert_self _ _⟩

theorem gram_quad (G H : Row V d) :
    (M V d * M V d) G H = (Fintype.card V:ℤ) * M V d G H +
      (M V d G H - (Fintype.card V:ℤ) * (1 : Matrix (Row V d) (Row V d) ℤ) G H) := by
  let n : ℤ := Fintype.card V
  let b := fun F => (M V d * A V d) G F - n * A V d G F
  have hb : ∑ F, b F * A V d H F = M V d G H -
      n * (1 : Matrix (Row V d) (Row V d) ℤ) G H := by
    rw [contract, sum_eq_single_of_mem ⊥ (mem_compl.mpr (root_missing H))]
    · rw [incidence_bot,one_mul,dite_eq_left (extend_col H (mem_compl.mpr (root_missing H)))]
      change (M V d * A V d) G (rootCol H) - n*A V d G (rootCol H) = _
      rw [Matrix.mul_apply,root_column,Matrix.one_apply]
      simp [root_column]
    · intro v hv hn
      rw [dite_eq_left (extend_col H hv)]
      unfold b
      rw [nonroot_column _ _ (by simp [Ne.symm hn,root_missing H])]
      simp [n]
  unfold b at hb
  simp_rw [sub_mul,mul_assoc n] at hb
  rw [sum_sub_distrib,← mul_sum] at hb
  rw [show M V d * M V d = (M V d * A V d) * (A V d)ᵀ from
    (Matrix.mul_assoc _ _ _).symm]
  exact eq_add_of_sub_eq' hb
end
end Kalai
#print axioms Kalai.gram_quad
