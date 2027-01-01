module
public import Laplacian
@[expose] public section


/-! Project the complete boundary to the ridges off the root. -/
open Finset HomotopyTypes Matrix
namespace Kalai
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {d : ℕ}
def tops (V : Type) [Fintype V] (d : ℕ) := (univ : Finset V).powersetCard (d+1)
abbrev Row (V : Type) [LinearOrder V] [Fintype V] [OrderBot V] (d : ℕ) := ↥(rows V d)
abbrev Col (V : Type) [Fintype V] (d : ℕ) := ↥(tops V d)
def A (V : Type) [LinearOrder V] [Fintype V] [OrderBot V] (d : ℕ) :
    Matrix (Row V d) (Col V d) ℤ := Matrix.of fun G F => boundary (cell F.val) G.val
def M (V : Type) [LinearOrder V] [Fintype V] [OrderBot V] (d : ℕ) := A V d * (A V d)ᵀ

omit [OrderBot V] [LinearOrder V] in
theorem col_iff {F : Finset V} : F ∈ tops V d ↔ F.card = d+1 := by simp [tops]
theorem root_missing (G : Row V d) : ⊥ ∉ G.val := (row_iff.mp G.property).1
theorem row_size (G : Row V d) : G.val.card = d := (row_iff.mp G.property).2

theorem contract (G : Row V d) (b : Col V d → ℤ) :
    ∑ F, b F * A V d G F =
    ∑ v ∈ G.valᶜ, incidence v G.val *
      (if h : insert v G.val ∈ tops V d then b ⟨_,h⟩ else 0) := by
  let z := fun F => if h : F ∈ tops V d then b ⟨F,h⟩ else 0
  change _ = boundary z G.val
  conv_rhs => rw [eq_sum_cell z,map_sum,Finset.sum_apply]
  have he : ∑ F, b F * A V d G F = ∑ F ∈ tops V d, z F * boundary (cell F) G.val := by
    rw [sum_subtype (p:=fun x => x ∈ tops V d) _ (fun _ => Iff.rfl)]
    exact sum_congr rfl (fun F _ => by simp [z,F.property,A])
  rw [he]
  simp_rw [map_smul,Pi.smul_apply,smul_eq_mul]
  apply sum_subset (subset_univ _)
  intro F _ hF
  simp [z,hF]

theorem extend_col (G : Row V d) {v : V} (hv : v ∈ G.valᶜ) :
    insert v G.val ∈ tops V d := by
  rw [col_iff,card_insert_of_notMem (mem_compl.mp hv),row_size]

omit [OrderBot V] in
theorem up_entry (F : Finset V) (z : Finset V → ℤ) :
    ∑ G, boundary (cell F) G * z G = up z F := by
  simp_rw [boundary_cell_apply,sum_mul]
  rw [sum_comm,up]
  refine sum_congr rfl (fun v _ => ?_)
  simp [ite_mul]

theorem dual (F : Col V d) (z : Finset V → ℤ)
    (hz : ∀ G, z G ≠ 0 → G ∈ rows V d) :
    ∑ G, A V d G F * z G.val = up z F.val := by
  rw [← up_entry]
  have he : ∑ G ∈ rows V d, boundary (cell F.val) G * z G =
      ∑ G, A V d G F * z G.val :=
    sum_subtype (p:=fun x => x ∈ rows V d) _ (fun _ => Iff.rfl) _
  rw [← he]
  apply sum_subset (subset_univ _)
  intro G _ hG
  rw [show z G = 0 from not_ne_iff.mp (mt (hz G) hG),mul_zero]

theorem gram_act (G : Row V d) (z : Finset V → ℤ) (hz : ∀ H, z H ≠ 0 → H ∈ rows V d) :
    (M V d *ᵥ proj d z) G = boundary (up z) G.val := by
  rw [M,← Matrix.mulVec_mulVec]
  change (∑ F, A V d G F * ∑ H, A V d H F * z H.val) = _
  simp_rw [dual _ z hz]
  rw [sum_congr rfl (fun _ _ => mul_comm _ _),contract,boundary_apply]
  refine sum_congr rfl (fun v hv => ?_)
  rw [dite_eq_left (extend_col G hv)]

end
end Kalai
#print axioms Kalai.gram_act
