module
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic
@[expose] public section


/-!
2612.09049v1, Section 2. The two palettes on the lattice and the norm
estimate in the ordered comparison. The probabilistic hypotheses behind
the within-colour estimate and the final energy pairing remain separate.
-/
open Finset
namespace PinnedSource

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Palette (d k : ℕ) :=
  (Fin d → Fin (6*k+1)) ⊕ (Fin d → Fin (3*k+1))

theorem palette_size (d k : ℕ) :
    Fintype.card (Palette d k) = (6*k+1)^d + (3*k+1)^d := by
  simp [Palette]

def near {d : ℕ} (x y : Site d) (k : ℕ) : Prop :=
  ∀ i, (x i - y i).natAbs ≤ 3*k

def residue (z : ℤ) (k : ℕ) : Fin (3*k+1) :=
  ⟨(z % (3*(k:ℤ)+1)).toNat, by
    have h := Int.emod_lt_of_pos z (show (0:ℤ) < 3*k+1 by omega)
    omega⟩

noncomputable def color {d : ℕ} (k : ℕ) (x : Site d) : Palette d k := by
  classical
  exact if h : near x 0 k then
      Sum.inl (fun i => ⟨(x i + 3*(k:ℤ)).toNat, by
        have h' := h i
        simp only [Pi.zero_apply, sub_zero] at h'
        omega⟩)
    else Sum.inr (fun i => residue (x i) k)

theorem separate {d k : ℕ} {x y : Site d}
    (ne : x ≠ y) (same : color k x = color k y) :
    ¬ near x 0 k ∧ ¬ near x y k := by
  classical
  unfold color at same
  split_ifs at same with hx hy hy
  · exfalso
    apply ne
    funext i
    have eq := congrArg Fin.val (congrFun (Sum.inl.inj same) i)
    have h := hx i
    have g := hy i
    simp only [Pi.zero_apply, sub_zero] at h g
    dsimp at eq
    omega
  · refine ⟨hx, ?_⟩
    intro h
    apply ne
    funext i
    let m : ℤ := 3 * (k:ℤ) + 1
    have hm : 0 < m := by unfold m; omega
    have eq := congrArg Fin.val (congrFun (Sum.inr.inj same) i)
    change (x i % m).toNat = (y i % m).toNat at eq
    have a := Int.emod_nonneg (x i) hm.ne'
    have b := Int.emod_nonneg (y i) hm.ne'
    have me : Int.ModEq m (y i) (x i) := show y i % m = x i % m by omega
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs me.dvd
    have e := h i
    unfold m
    omega

section
variable {E : Type*} [NormedAddCommGroup E]

theorem palette_bound {D : ℕ} (v : Fin D → E) :
    ‖∑ i, v i‖ ^ 2 ≤ (D : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have h := norm_sum_le univ v
  have h' := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖v i‖)
  rw [card_univ, Fintype.card_fin] at h'
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans h'

/-- The within-colour second moment estimate implies the total error estimate.
The finite index type can be the set of active scales. -/
theorem error_bound {K : Type*} [Fintype K] (D : K → ℕ) (e : K → ℝ)
    (f : E) (v : ∀ k, Fin (D k) → E)
    (he : ∀ k, 0 ≤ e k) (hv : ∀ k, ∑ i, ‖v k i‖ ^ 2 ≤ e k * ‖f‖ ^ 2) :
    ‖∑ k, ∑ i, v k i‖ ≤ (∑ k, Real.sqrt (D k * e k)) * ‖f‖ := by
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  have hs : 0 ≤ (D k : ℝ) * e k := mul_nonneg (by positivity) (he k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hs, mul_assoc]
  exact (palette_bound (v k)).trans (mul_le_mul_of_nonneg_left (hv k) (by positivity))

theorem comparison {δ V A B : ℝ} (hδ : δ < 1) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (error : B ≤ δ*V) (pairing : V - B ≤ Real.sqrt A * Real.sqrt V) :
    (1-δ)^2 * V ≤ A := by
  have hl : (1-δ)*V ≤ Real.sqrt A * Real.sqrt V := by linarith
  have h := pow_le_pow_left₀ (mul_nonneg (by linarith) hV) hl 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hV] at h
  rcases hV.eq_or_lt with hh | hh
  · simpa [← hh] using hA
  · apply le_of_mul_le_mul_right _ hh
    rw [mul_assoc, ← sq]
    exact h
end
end PinnedSource
#print axioms PinnedSource.palette_size
#print axioms PinnedSource.separate
#print axioms PinnedSource.error_bound
#print axioms PinnedSource.comparison
