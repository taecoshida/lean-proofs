module
public import Orthogonality
@[expose] public section

/-! The palette estimate uses no independence between tests.
Only a site of the same color has to be absent from a later test. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U C : Type} [Fintype B] [Fintype U] [Fintype C]
  (p : Fin n → Prob B) (q : Prob U)

theorem combine (v : C → Obs n B U) :
    E p q ((∑ c, v c)*(∑ c, v c)) ≤ (Fintype.card C:ℝ) * ∑ c, E p q (v c*v c) := by
  rw [← map_sum]
  conv_rhs => rw [← smul_eq_mul,← map_smul]
  apply mono
  intro x
  unfold Obs at *
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  simpa only [sq,card_univ] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun c => v c x)

def localRule (col : Fin n → C) (b : Fin n → Obs n B U) : Prop :=
  (∀ i, bit (b i)) ∧ (∀ i j, i ≤ j → blind j (b i)) ∧
  ∀ i j, i < j → col i = col j → blind i (b j)

def error (p : Fin n → Prob B) (f : Obs n B U) (b : Fin n → Obs n B U) :=
  ∑ i, b i * diff p f i

theorem color_variance (col : Fin n → C) (b : Fin n → Obs n B U) (hb : localRule col b)
    {ε : ℝ} (he : ∀ i, E p q (b i) ≤ ε) {f : Obs n B U} (hf : plain f) :
    E p q (error p f b * error p f b) ≤ Fintype.card C * ε * variance p q f := by
  classical
  let s := fun c => univ.filter (fun i => col i = c)
  let v := fun c => ∑ i ∈ s c, b i * diff p f i
  have eq : ∑ c, v c = error p f b := sum_fiberwise univ col _
  have h₀ (c : C) : E p q (v c * v c) =
      ∑ i ∈ s c, E p q ((b i * diff p f i)*(b i * diff p f i)) := by
    apply same_color p q f b (s c)
    intro i hi j hj hij
    rcases hij.eq_or_lt with h|h
    · subst j; exact hb.2.1 i i le_rfl
    exact hb.2.2 i j h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [← eq,decompose p q hf,mul_assoc]
  refine (combine p q v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [h₀]
  unfold s
  rw [sum_fiberwise univ col (fun i => E p q ((b i*diff p f i)*(b i*diff p f i))),mul_sum]
  exact sum_le_sum fun i _ => failure p q hf i (hb.1 i) (hb.2.1 i) (he i)

theorem color_pair (col : Fin n → C) (b : Fin n → Obs n B U) (hb : localRule col b)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ i, E p q (b i) ≤ ε) {f : Obs n B U} (hf : plain f) :
    E p q (center p q f * error p f b) ≤ Real.sqrt (Fintype.card C * ε) * variance p q f := by
  have hv : 0 ≤ variance p q f := square p q _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine (cauchy p q _ _).trans ?_
  change variance p q f * _ ≤ _
  exact (mul_le_mul_of_nonneg_left (color_variance p q col b hb he hf) hv).trans_eq (by ring)

open PinnedSource
omit [Fintype B] [Fintype U] in
theorem lattice_rule {d k : ℕ} (x : Fin n ↪ Site d) (b : Fin n → Obs n B U)
    (hb : ∀ i, bit (b i)) (h : ∀ i j, (¬j < i ∨ (¬near (x j) 0 k ∧ ¬near (x j) (x i) k)) →
      blind j (b i)) : localRule (fun i => color k (x i)) b :=
  ⟨hb,fun i j hij => h i j (.inl hij.not_gt),fun i j hij he =>
    h j i (.inr (separate (x.injective.ne hij.ne) he))⟩
end
end Ordered
#print axioms Ordered.color_variance
#print axioms Ordered.color_pair
#print axioms Ordered.lattice_rule
