module
public import BoxMoves
@[expose] public section

/-! A finite-volume Poincaré inequality for the actual one-pin cube.
This estimate is for fixed volume. It does not assert a uniform gap. -/
open PinnedSource
namespace Ordered
noncomputable section
variable {d n r : ℕ}

def point : Prob Unit := ⟨fun _ => 1,by simp,by simp⟩

theorem site_exists (hd : 1 ≤ d) (hr : 1 ≤ r) : 0 < m d r := by
  apply (Set.ncard_pos (finiteBox d r)).mpr
  let x : Site d := fun _ => 1
  refine ⟨x,?_,fun _ => hr⟩
  intro hx
  have : (1:ℤ) = 0 := congrFun hx ⟨0,hd⟩
  contradiction

def box_energy (p : unitInterval) (e : Fin n ↪ Site d) (f : (Fin n → Bool) → ℝ) :=
  energy (iid n p) point (grant e) (fun x => f x.1)

def box_variance (p : unitInterval) (f : (Fin n → Bool) → ℝ) :=
  variance (iid n p) point (fun x => f x.1)

theorem poincare {e : Fin n ↪ Site d} (h : connectedOrder e)
    (p : unitInterval) (f : (Fin n → Bool) → ℝ) :
    (p:ℝ)^n * box_variance p f ≤ n * box_energy p e f :=
  force_region p point (allowed_order h) (fun x => f x.1) (fun _ _ he => congrArg f he)

theorem finite_box (hd : 1 ≤ d) (hr : 1 ≤ r) (p : unitInterval) (hp : 0 < (p:ℝ)) :
    ∃ e : Fin (m d r) ↪ Site d, Set.range e = freeBox d r ∧
      0 < (p:ℝ)^m d r / m d r ∧
      ∀ f : (Fin (m d r) → Bool) → ℝ,
        ((p:ℝ)^m d r / m d r)*box_variance p f ≤ box_energy p e f := by
  obtain ⟨e,he,ho⟩ := ordering d r
  have hm : 0 < (m d r:ℝ) := by exact_mod_cast site_exists hd hr
  refine ⟨e,he,by positivity,fun f => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_comm (box_energy p e f)]
  exact poincare ho p f

theorem boxed_small (hd : 1 ≤ d) (hr : 1 ≤ r) (p : unitInterval) (hp : 0 < (p:ℝ))
    {V : ℕ} (hV : m d r ≤ V) :
    ∃ e : Fin (m d r) ↪ Site d, Set.range e = freeBox d r ∧
      ∀ f : (Fin (m d r) → Bool) → ℝ,
        box_variance p f ≤ (V:ℝ) * ((p:ℝ)^V)⁻¹ * box_energy p e f := by
  obtain ⟨e,he,ho⟩ := ordering d r
  refine ⟨e,he,fun f => ?_⟩
  have hm : 0 < (m d r:ℝ) := by exact_mod_cast site_exists hd hr
  have h := poincare ho p f
  have hv : 0 ≤ box_variance p f := square _ _ _
  have en : 0 ≤ box_energy p e f := nonneg_of_mul_nonneg_right
    ((mul_nonneg (pow_nonneg hp.le _) hv).trans h) hm
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (box_variance p f)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le p.property.2 hV) hv).trans
    (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) en))
end
end Ordered
#print axioms Ordered.poincare
#print axioms Ordered.finite_box
#print axioms Ordered.boxed_small
