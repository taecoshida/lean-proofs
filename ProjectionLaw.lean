module
public import LocalTests
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


open PinnedSource
variable {e : Fin n ↪ Site d} {V : ℕ} {K : Type} [Fintype K]

theorem marginal (g : Obs n Bool U) (f : Obs n Bool Unit)
    (h : ∀ x u, g (x,u) = f (x,())) : E (iid n p) q g = E (iid n p) point f := by
  rw [E_apply,E_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [h,mass,← sum_mul,q.norm,point,one_mul,Fintype.sum_unique]

theorem marginal_var (f : (Fin n → Bool) → ℝ) :
    Ordered.variance (iid n p) q (fun x => f x.1) = box_variance p f := by
  have he := marginal p q (fun x => f x.1) (fun x => f x.1) (fun _ _ => rfl)
  apply marginal
  intro x u
  simp only [Pi.mul_apply,center,Pi.sub_apply,he]

theorem marginal_energy (e : Fin n ↪ Site d) (f : (Fin n → Bool) → ℝ) :
    Ordered.energy (iid n p) q (grant e) (fun x => f x.1) = box_energy p e f := by
  refine sum_congr rfl fun i _ => marginal p q _ _ ?_
  intro x u
  simp only [Pi.mul_apply,bernoulli_variance]
  rfl

def rate (p : unitInterval) (V : ℕ) :=
  (p:ℝ)^V / (2 * (V + 4 * factor p V))

theorem rate_pos (hp : 0 < (p:ℝ)) (hV : 0 < V) : 0 < rate p V := by
  unfold rate factor
  positivity

theorem test_box (hp : 0 < (p:ℝ)) (hV : 0 < V)
    (T : Tests p q e k V K) (ho : connectedOrder e) (hk : k ≤ n) (hv : k ≤ V)
    (f : (Fin n → Bool) → ℝ) :
    rate p V * box_variance p f ≤ box_energy p e f := by
  have h := full_cost p q T hp ho hk (fun x => f x.1) (fun _ _ he => congrArg f he)
  rw [marginal_var,marginal_energy] at h
  have he : 0 ≤ box_energy p e f :=
    sum_nonneg (s:=univ) fun i _ => term_pos p point (allowed_order ho).1 (fun x => f x.1) i
  have hy : 0 ≤ box_variance p f := square _ _ _
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by unfold factor; positivity),mul_comm (box_energy _ _ _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le p.property.2 hv) hy).trans
    (h.trans (mul_le_mul_of_nonneg_right ?_ he))
  gcongr

#print axioms marginal_var
#print axioms marginal_energy
#print axioms test_box
end
end Unpin
