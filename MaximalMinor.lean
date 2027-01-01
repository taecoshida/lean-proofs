module
public import KalaiDet
@[expose] public section


/-! Every nonzero ordered minor presents the middle integral
homology of its full-skeleton complex. -/
open Finset Matrix HomotopyTypes Module
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {d : ℕ}
variable (c : Row V d → Col V d)

def simplex (i : Row V d) := (c i).val
def faces : Set (Finset V) := {G | G.card ≤ d ∨ G ∈ Set.range (simplex c)}
def minor := (A V d).submatrix id c
abbrev presentation := Submodule.span ℤ (Set.range (minor c).col)

theorem top_size (i : Row V d) : (simplex c i).card = d+1 := col_iff.mp (c i).property

theorem size_bound {G : Finset V} (hg : G ∈ faces c) : G.card ≤ d+1 := by
  rcases hg with h|⟨i,rfl⟩
  · omega
  · exact (top_size c i).le

theorem complex : IsComplex (faces c) := by
  intro G h H hs
  rcases eq_or_ssubset_of_subset hs with rfl | hlt
  · exact h
  have := card_lt_card hlt
  have := size_bound c h
  exact Or.inl (by omega)

theorem column_set : columns (faces c) d = Set.range (minor c).col := by
  ext v
  constructor
  · rintro ⟨F,(h|⟨i,rfl⟩),hc,rfl⟩
    · omega
    · exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨simplex c i,Or.inr ⟨i,rfl⟩,top_size c i,rfl⟩

theorem lift_row (i : Row V d) : boundary (cell (rootCol i).val) ∈ cycles (faces c) d := by
  refine ⟨?_,boundary_boundary _⟩
  intro G hg
  rw [boundary_cell_apply] at hg
  obtain ⟨v,hv,he⟩ := exists_ne_zero_of_sum_ne_zero hg
  have h : (rootCol i).val.erase v = G := by by_contra hn; exact he (ite_eq_right hn)
  have hc : G.card = d := by
    rw [← h,card_erase_of_mem hv,col_iff.mp (rootCol i).property,Nat.succ_sub_one]
  exact ⟨Or.inl hc.le,hc⟩

theorem present :
    Nonempty (Homology (faces c) d ≃ₗ[ℤ] ((Row V d → ℤ) ⧸ presentation c)) := by
  let p := (presentation c).mkQ.comp ((proj d).comp (cycles (faces c) d).subtype)
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let z := ∑ i : Row V d, y i • boundary (cell (rootCol i).val)
    have hz : z ∈ cycles (faces c) d :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (lift_row c i))
    have he : proj d z = y := by
      unfold z
      rw [map_sum]
      funext j
      rw [Finset.sum_apply]
      simp_rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change (∑ i, y i * A V d j (rootCol i)) = _
      simp [root_column]
    refine ⟨⟨z,hz⟩,?_⟩
    change Submodule.Quotient.mk (proj d z) = _
    rw [he]
  have hk : ((chains (faces c) (d+1)).map boundary).comap (cycles (faces c) d).subtype = p.ker := by
    ext z
    rw [← Submodule.Quotient.mk_eq_zero,projected_zero,column_set]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (p.quotKerEquivOfSurjective hs)⟩

theorem order (h : (minor c).det ≠ 0) :
    Nat.card (Homology (faces c) d) = (minor c).det.natAbs := by
  obtain ⟨e⟩ := present c
  rw [Nat.card_congr e.toEquiv]
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero h
  let b := Pi.basisFun ℤ (Row V d)
  have hc := Submodule.natAbs_det_basis_change b _ (Basis.span hi)
  rw [show (Subtype.val ∘ ⇑(Basis.span hi)) = (minor c).col by funext i; simp [Basis.span_apply],
    Basis.det_apply,show b.toMatrix (minor c).col = minor c by ext i j; simp [b,Basis.toMatrix_apply]] at hc
  exact hc.symm
end
end Kalai
#print axioms Kalai.present
#print axioms Kalai.order
