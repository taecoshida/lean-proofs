import DirectSummand
import Uniform

/-! Minimum among pairs with precisely the optimal common top-face count.
The vertex bounds are uniform over both groups and the removed summand. -/
open Finset HomotopyTypes HomotopyTypes.Blocks VertexCost Real Filter Topology
namespace Layers
noncomputable section
variable {A G H : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]

def admissible (d : ℕ) (A H : Type) [AddCommGroup A] [AddCommGroup H] (n : ℕ) :=
  d+1 ≤ n ∧ ∃ X Y : Set (Finset (Fin n)), RealizesTree d X A ∧ RealizesTree d Y H ∧
    (extra d X Y).card = dist A H ∧ (extra d Y X).card = dist A H

def minPair (d : ℕ) (A H : Type) [AddCommGroup A] [AddCommGroup H] :=
  sInf {n | admissible d A H n}

variable [Finite A] [Finite G] [Finite H] [Nontrivial A] {d : ℕ}

theorem pair_bounds (hd : 2 ≤ d) (e : A ≃+ G × H) :
    admissible d A H (minPair d A H) ∧ ordinary d A ≤ minPair d A H ∧
    (minPair d A H:ℝ) ≤ alpha d A*d + 420*alpha d A*√d := by
  obtain ⟨N,hN,hb,Z,_,hx,hy,_,h1,h2,_⟩ := direct_summand hd e
  have h : admissible d A H N := ⟨hN,_,_,hx,hy,h2,h1⟩
  have ht : admissible d A H (minPair d A H) := Nat.sInf_mem (s:={n | admissible d A H n}) ⟨N,h⟩
  refine ⟨ht,?_,(Nat.cast_le.mpr (Nat.sInf_le (s:={n | admissible d A H n}) h)).trans hb⟩
  obtain ⟨_,X,_,⟨a,b,c,f,g,_,r,u,_⟩,_⟩ := ht
  exact Nat.sInf_le (s:={n | admits d A n}) (tree_admits A ⟨X,⟨a,b,f,g⟩,c,r,u⟩)

theorem pair_ratio (hd : 2 ≤ d) (e : A ≃+ G × H) :
    (VertexCost.loss d)⁻¹ ≤ (minPair d A H:ℝ)/(alpha d A*d) ∧
      (minPair d A H:ℝ)/(alpha d A*d) ≤ gain d := by
  obtain ⟨_,hl,hu⟩ := pair_bounds hd e
  have hd0 : 0 < d := by omega
  have ha := zero_lt_one.trans_le (alpha_ge A d)
  constructor
  · refine (two_sided A hd false).1.trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    refine hu.trans (le_of_eq ?_)
    unfold gain
    have hs : 0 < √(d:ℝ) := by positivity
    field_simp; linarith only [sq_sqrt (show (0:ℝ) ≤ d by positivity)]

theorem pair_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (A G H : Type) [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]
      [Finite A] [Finite G] [Finite H] [Nontrivial A], (A ≃+ G × H) →
      |(minPair d A H:ℝ)/(alpha d A*d) - 1| < ε := by
  filter_upwards [eventually_ge_atTop 2,
    loss_limit.eventually_const_lt (show 1-ε < 1 by linarith),
    gain_limit.eventually_lt_const (show 1 < 1+ε by linarith)] with d hd hl hu
  intro B C D _ _ _ _ _ _ _ e
  obtain ⟨h1,h2⟩ := pair_ratio hd e
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem pair_fixed (hd : 2 ≤ d) (e : A ≃+ G × H) :
    (d:ℝ)/(exp 1 * VertexCost.loss d) * x d A ≤ minPair d A H ∧
      (minPair d A H:ℝ) ≤ 421*d*x d A := by
  have hd0 : 0 < d := by omega
  have ha := zero_lt_one.trans_le (alpha_ge A d)
  have h0 : 0 < VertexCost.loss d := by unfold VertexCost.loss; positivity
  obtain ⟨h1,h2⟩ := phi_bounds (alpha_ge A d)
  rw [alpha_spec] at h1 h2
  constructor
  · have h := (pair_ratio hd e).1
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ h0] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left h (exp_pos 1).le]
  · have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hs : √d ≤ (d:ℝ) := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ d by positivity),sqrt_nonneg (d:ℝ)]
    refine (pair_bounds hd e).2.2.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hs ha.le,
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) d)]
end
end Layers
#print axioms Layers.pair_bounds
#print axioms Layers.pair_uniform
#print axioms Layers.pair_fixed
