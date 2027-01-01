module
public import BinaryLaw
@[expose] public section

/-! Forcing a connected region open with the exterior fixed. The rule
needs to be enabled once all predecessors have been opened. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {U : Type} [Fintype U] (p : unitInterval) (q : Prob U)
def legal (a : Fin n → Obs n Bool U) :=
  (∀ i, bit (a i)) ∧ (∀ i, blind i (a i)) ∧
    ∀ i x, (∀ j, j < i → x.1 j = true) → a i x = 1

def stepCost (f : Obs n Bool U) (i : Fin n) : Obs n Bool U :=
  fun x => (f (force x (i.val+1)) - f (force x i.val))^2
def motion (f : Obs n Bool U) : Obs n Bool U :=
  fun x => (f x - f (force x n))^2

theorem force_step {a : Fin n → Obs n Bool U} (ha : legal a) (f : Obs n Bool U) (i : Fin n) :
    (p:ℝ)^(i.val+1) * E (iid n p) q (stepCost f i) ≤
      E (iid n p) q (a i * localVar (iid n p) i f) := by
  have hn : ∀ x, 0 ≤ (a i * changeCost f i) x := by
    intro x
    rw [Pi.mul_apply]
    exact mul_nonneg (by rcases ha.1 i x with h|h <;> simp [h]) (sq_nonneg _)
  have hf := force_cost p q i.val _ hn
  have he : (fun x => (a i * changeCost f i) (force x i.val)) = stepCost f i := by
    funext x
    have hh := ha.2.2 i (force x i.val) (fun j hj => opened _ j _ hj)
    rw [Pi.mul_apply,hh,one_mul]
    simp only [stepCost,force_next,changeCost]
  rw [he] at hf
  rw [pow_succ',mul_assoc,← avg_cost]
  have eq : a i * ((p:ℝ) • avg (iid n p) i (changeCost f i)) =
      (p:ℝ) • (a i * avg (iid n p) i (changeCost f i)) := mul_smul_comm _ _ _
  rw [eq,map_smul,extract _ _ (ha.2.1 i),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hf p.property.1

omit [Fintype U] in
theorem telescoped (f : Obs n Bool U) (x) : motion f x ≤ n * ∑ i, stepCost f i x := by
  let g := fun j => f (force x j)
  have he : ∑ i : Fin n, (g (i.val+1) - g i.val) = g n - g 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i),sum_range_sub]
  have hb := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin n => g (i.val+1) - g i.val)
  rw [he,card_univ,Fintype.card_fin,sub_sq_comm] at hb
  exact hb

theorem force_motion {a : Fin n → Obs n Bool U} (ha : legal a) (f : Obs n Bool U) :
    (p:ℝ)^n * E (iid n p) q (motion f) ≤ n * energy (iid n p) q a f := by
  have hu : E (iid n p) q (motion f) ≤ (n:ℝ) * ∑ i, E (iid n p) q (stepCost f i) := by
    rw [← map_sum]
    conv_rhs => rw [← smul_eq_mul,← map_smul]
    apply mono
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,Obs,Finset.sum_apply]
    exact telescoped f x
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg p.property.1 _)).trans ?_
  rw [mul_left_comm,mul_sum,energy]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.property.1 p.property.2 i.isLt)
    (pos _ _ (fun _ => sq_nonneg _))).trans (force_step p q ha f i)

theorem deviation (f : Obs n Bool U) (c : ℝ) :
    variance (iid n p) q f ≤ E (iid n p) q (fun x => (f x - c)^2) := by
  let m := E (iid n p) q f
  have he : (fun x => (f x - c)^2) =
      center (iid n p) q f * center (iid n p) q f +
      ((2*(m-c)) • center (iid n p) q f) + (fun _ => (m-c)^2) := by
    funext x
    simp only [center,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,m]
    ring
  have hz : E (iid n p) q (center (iid n p) q f) = 0 := by rw [center,map_sub,const,sub_self]
  rw [he,map_add,map_add,map_smul,hz,smul_zero,add_zero,const]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem force_region {a : Fin n → Obs n Bool U} (ha : legal a)
    (f : Obs n Bool U) (hf : plain f) :
    (p:ℝ)^n * variance (iid n p) q f ≤ n * energy (iid n p) q a f := by
  let : Nonempty U := by
    by_contra! he
    have : (0:ℝ) = 1 := by simpa using q.norm
    exact zero_ne_one this
  let x₀ : State n Bool U := (fun _ => true,Classical.arbitrary U)
  have he : motion f = fun x => (f x - f x₀)^2 := by
    funext x
    unfold motion
    rw [hf (force x n) x₀ (funext (fun i => opened _ i n i.isLt))]
  have h := force_motion p q ha f
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left (deviation p q f (f x₀)) (pow_nonneg p.property.1 _)).trans h

end
end Ordered
#print axioms Ordered.force_step
#print axioms Ordered.force_motion
#print axioms Ordered.force_region
