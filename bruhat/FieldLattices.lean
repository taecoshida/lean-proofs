import OldVertices
import Mathlib.Algebra.Module.Lattice.Basic
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


open Module
abbrev F := ℚ_[3]
abbrev Plane := Fin 2 → F
abbrev FM := M F
abbrev inc := algebraMap R F

theorem inc_inj : Function.Injective inc := IsFractionRing.injective R F
theorem inc_ne {s : R} (hs : s ≠ 0) : inc s ≠ 0 :=
  fun he => hs (inc_inj (he.trans (map_zero _).symm))

def span (A : FM) := Submodule.span R (Set.range A.col)
def full (L : Submodule R Plane) :=
  L.FG ∧ Submodule.span F (L : Set Plane) = ⊤

theorem frame_of_full (L : Submodule R Plane) (h : full L) :
    ∃ A : FM, A.det ≠ 0 ∧ span A = L := by
  let : Submodule.IsLattice F L := Submodule.IsLattice.of_fg F h.1
  have h₂ : finrank R L = 2 := by
    rw [← Submodule.IsLattice.finrank_span_eq_finrank F L,h.2]
    simp [Plane]
  obtain ⟨b,hb⟩ := Submodule.IsLattice.exists_basis_linearIndependent F L
  let c := b.reindex (finCongr h₂)
  let A : FM := Matrix.of fun i j => (c j).val i
  have hi : LinearIndependent F A.col := Submodule.IsLattice.basis_linearIndependent F L c
  refine ⟨A,(Matrix.isUnit_iff_isUnit_det A).mp (linearIndependent_col_iff_isUnit.mp hi)
    |>.ne_zero,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (c i).property
  intro x hx
  let y : L := ⟨x,hx⟩
  apply (Submodule.mem_span_range_iff_exists_fun R).mpr
  refine ⟨c.equivFun y,?_⟩
  have ht := congrArg (L.subtype) (c.sum_equivFun y)
  simp only [map_sum,map_smul] at ht
  exact ht

theorem full_frame (A : FM) (ha : A.det ≠ 0) : full (span A) := by
  refine ⟨Submodule.fg_span (Set.finite_range _),eq_top_iff.mpr ?_⟩
  intro v _
  have h : Set.range A.col ⊆ (span A : Set Plane) := Submodule.subset_span
  apply Submodule.span_mono h
  apply (Submodule.mem_span_range_iff_exists_fun F).mpr
  let w := A⁻¹ *ᵥ v
  refine ⟨w,?_⟩
  have he : A *ᵥ w = v := by
    rw [show w = A⁻¹ *ᵥ v from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
      one_mulVec]
  refine Eq.trans ?_ he
  funext i
  simp [Finset.sum_apply,mulVec,dotProduct,Matrix.col,mul_comm]

theorem integral_rep (A : FM) (ha : A.det ≠ 0) :
    ∃ (a : R) (B : Mat), a ≠ 0 ∧ B.det ≠ 0 ∧ inc.mapMatrix B = (inc a) • A := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    Finset.univ (fun x : Fin 2 × Fin 2 => A x.1 x.2)
  have h (i j : Fin 2) : ∃ t : R, inc t = inc b.val * A i j := by
    obtain ⟨t,ht⟩ := hb (i,j) (Finset.mem_univ _)
    exact ⟨t,ht.trans (Algebra.smul_def _ _)⟩
  choose B hB using h
  have he : inc.mapMatrix (Matrix.of B) = (inc b.val) • A := Matrix.ext hB
  have hn := nonZeroDivisors.ne_zero b.property
  refine ⟨b.val,Matrix.of B,hn,?_,he⟩
  intro hz
  have hh := congrArg Matrix.det he
  rw [← RingHom.map_det,det_smul,hz,map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (inc_ne hn)) ha hh.symm

#print axioms frame_of_full
#print axioms full_frame
#print axioms integral_rep
end
end KSProbe.BT
