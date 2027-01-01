module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic
@[expose] public section


/-! A uniform column bound via the trace of the Gram matrix.
The quotient formula is the lattice index theorem in Mathlib. -/
open Matrix Module Finset
namespace TorsionBound
noncomputable section
variable {I : Type} [Fintype I]

theorem prod_of_sum (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (K : ℝ)
    (hs : ∑ i, z i ≤ Fintype.card I * K) : ∏ i, z i ≤ K ^ Fintype.card I := by
  cases isEmpty_or_nonempty I with
  | inl e => simp
  | inr e =>
    have hpos : 0 < (Fintype.card I : ℝ) := by positivity
    have h := Real.geom_mean_le_arith_mean univ (fun _ : I => 1) z
      (by simp) (by simpa using Fintype.card_pos (α:=I)) (fun i _ => hz i)
    simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have hp : 0 ≤ ∏ i, z i := prod_nonneg (fun i _ => hz i)
    have hh := h.trans ((div_le_iff₀ hpos).mpr (show ∑ i, z i ≤ K * Fintype.card I by rwa [mul_comm K]))
    have hk := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hh (Fintype.card I)
    rwa [Real.rpow_inv_natCast_pow hp Fintype.card_pos.ne'] at hk

variable [DecidableEq I]
theorem gram_bound (B : Matrix I I ℝ) (K : ℝ)
    (hw : ∀ j, ∑ i, (B i j)^2 ≤ K) : B.det^2 ≤ K ^ Fintype.card I := by
  have h := isHermitian_conjTranspose_mul_self B
  have htr : (Bᴴ * B).trace ≤ Fintype.card I * K := by
    calc
      _ = ∑ j, ∑ i, (B i j)^2 := by simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial,pow_two]
      _ ≤ ∑ _j : I, K := sum_le_sum (fun j _ => hw j)
      _ = _ := by simp
  have he := h.trace_eq_sum_eigenvalues
  have hd := h.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id,id_eq,det_mul,det_conjTranspose,star_trivial] at he hd
  rw [pow_two,hd]
  exact prod_of_sum _ (eigenvalues_conjTranspose_mul_self_nonneg B) K (he ▸ htr)

def embedZ : (I → ℤ) →ₗ[ℤ] (I → ℝ) where
  toFun v i := (v i : ℝ)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem index_bound (b : Basis I ℝ (I → ℝ)) (v : I → I → ℤ)
    (hv : ∀ i, embedZ (v i) = b i) (K : ℝ) (hw : ∀ j, ∑ i, (b j i)^2 ≤ K) :
    Finite ((I → ℤ) ⧸ Submodule.span ℤ (Set.range v)) ∧
    (Nat.card ((I → ℤ) ⧸ Submodule.span ℤ (Set.range v)) : ℝ)^2 ≤ K ^ Fintype.card I := by
  have hi : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp embedZ
    rw [show embedZ ∘ v = b from funext hv]
    exact b.linearIndependent.restrict_scalars (by
      intro x y h; simpa using h)
  let A := (Pi.basisFun ℤ I).toMatrix v
  let B := (Pi.basisFun ℝ I).toMatrix b
  have hm : A.map (fun x => (x : ℝ)) = B := by
    ext i j
    simp [A,B,Basis.toMatrix_apply,← hv,embedZ]
  have he : (A.det : ℝ) = B.det := by rw [Int.cast_det,hm]
  have hne : A.det ≠ 0 := by
    intro he'
    rw [he',Int.cast_zero] at he
    have hn := ((Pi.basisFun ℝ I).isUnit_det b).ne_zero
    rw [Basis.det_apply] at hn
    exact hn he.symm
  have hc : A.det.natAbs = Nat.card ((I → ℤ) ⧸ Submodule.span ℤ (Set.range v)) := by
    have h := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ I) _ (Basis.span hi)
    rw [show (Subtype.val ∘ ⇑(Basis.span hi)) = v by funext i; simp [Basis.span_apply],
      Basis.det_apply] at h
    exact h
  constructor
  · exact (Nat.card_pos_iff.mp (hc ▸ Int.natAbs_pos.mpr hne)).2
  rw [← hc, Nat.cast_natAbs,Int.cast_abs, sq_abs, he]
  apply gram_bound B
  simpa [B,Basis.toMatrix_apply] using hw
end
end TorsionBound
#print axioms TorsionBound.index_bound
