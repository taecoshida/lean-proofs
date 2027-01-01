module
public import WalkCost
public import BillBound
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


variable {g : Fin n → Obs n Bool U}

theorem compare_site (ha : ∀ i, bit (a i)) (hz : ∀ i, blind i (a i))
    (hg : ∀ i, bit (g i)) (hb : ∀ i, blind i (g i))
    (f : Obs n Bool U) {W : Finset (Fin n)} {V : ℕ} (hv : W.card ≤ V)
    {i : Fin n} (h : ∀ x, a i x = 1 → f (change x i true) ≠ f x → i ∈ W ∧ reaches g x W) :
    (p:ℝ)^V * E (iid n p) q (a i * localVar (iid n p) i f) ≤
      (4^(V+1) * (2:ℝ)^V) * ∑ j ∈ W, E (iid n p) q (g j * localVar (iid n p) j f) := by
  have he : E (iid n p) q (a i * changeCost f i) ≤
      (4:ℝ)^(V+1) * E (iid n p) q (bill g f W) := by
    conv_rhs => rw [← smul_eq_mul,← map_smul]
    apply mono
    intro x
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    have hn := mul_nonneg (show (0:ℝ) ≤ 4^(V+1) by positivity) (bill_pos hg f W x)
    rcases ha i x with he|he
    · rw [he,zero_mul]; exact hn
    rw [he,one_mul]
    by_cases hx : f (change x i true) = f x
    · simpa [changeCost,hx] using hn
    obtain ⟨hi,hw⟩ := h x he hx
    exact accessible hg f hw hv hi
  rw [weighted p q i _ (hz i),← mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg p.property.1 _)).trans ?_
  rw [mul_left_comm,mul_assoc ((4:ℝ)^(V+1))]
  exact mul_le_mul_of_nonneg_left (bill_bound p q hg hb f hv) (by positivity)

def factor (p : unitInterval) (V : ℕ) : ℝ :=
  4^(V+1) * 2^V * V / (p:ℝ)^V

theorem compare_rules (hp : 0 < (p:ℝ)) (ha : ∀ i, bit (a i)) (hz : ∀ i, blind i (a i))
    (hg : ∀ i, bit (g i)) (hb : ∀ i, blind i (g i))
    (f : Obs n Bool U) {W : Fin n → Finset (Fin n)} {V : ℕ} (hv : ∀ i, (W i).card ≤ V)
    (ho : ∀ j, #{i | j ∈ W i} ≤ V)
    (h : ∀ i x, a i x = 1 → f (change x i true) ≠ f x → i ∈ W i ∧ reaches g x (W i)) :
    energy (iid n p) q a f ≤ factor p V * energy (iid n p) q g f := by
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((p:ℝ)^V),energy,mul_sum]
  refine (sum_le_sum (s:=univ) fun i _ => compare_site p q ha hz hg hb f (hv i) (h i)).trans ?_
  rw [← mul_sum,mul_assoc _ (V:ℝ)]
  exact mul_le_mul_of_nonneg_left (congestion ho (term_pos p q hg f)) (by positivity)

#print axioms compare_site
#print axioms compare_rules
end
end Unpin
