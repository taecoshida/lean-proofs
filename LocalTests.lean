module
public import CompareRules
public import ConnectedMoves
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


open PinnedSource
variable {e : Fin n ↪ Site d} {V : ℕ} {K : Type} [Fintype K]

/-- A test uses earlier sites and an independent auxiliary coordinate.
No inequality for variance or spectral gap is included in the data. -/
structure Tests (p : unitInterval) (q : Prob U) (e : Fin n ↪ Site d) (k V : ℕ)
    (K : Type) [Fintype K] where
  depth : K → ℕ
  ε : K → ℝ
  a : Fin n → Obs n Bool U
  b : K → Fin n → Obs n Bool U
  W : Fin n → Finset (Fin n)
  success : ∀ i, bit (a i)
  failure : ∀ j i, bit (b j i)
  support : ∀ j i r, (¬r < i ∨ (¬near (e r) 0 (depth j) ∧ ¬near (e r) (e i) (depth j))) →
    blind r (b j i)
  split : ∀ i, 1 - a i = ∑ j, b j i
  nonneg : ∀ j, 0 ≤ ε j
  rare : ∀ j i, E (iid n p) q (b j i) ≤ ε j
  small : penalty d depth ε ≤ 1/2
  size : ∀ i, (W i).card ≤ V
  overlap : ∀ j, #{i | j ∈ W i} ≤ V
  enter : ∀ i, k ≤ i.val → ∀ x, a i x = 1 →
    i ∈ W i ∧ linked e (W i) ∧ ∃ w ∈ W i, e w ∈ cluster (restored e k x) 0

variable (T : Tests p q e k V K)
include T

theorem test_blind (i : Fin n) : blind i (T.a i) := by
  have ho : blind i (1 : Obs n Bool U) := fun _ _ => rfl
  have heq : T.a i = 1 - ∑ j, T.b j i := by rw [← T.split,sub_sub_cancel]
  rw [heq]
  exact ho.sub (blind_sum fun j => T.support j i i (Or.inl (lt_irrefl _)))

theorem ordered_cost (f : Obs n Bool U) (hf : plain f) :
    Ordered.variance (iid n p) q f ≤ 4 * Ordered.energy (iid n p) q T.a f := by
  have h := ordered_lattice (iid n p) q e T.depth T.a T.b T.ε T.success T.failure T.support
    T.split T.nonneg T.rare (lt_of_le_of_lt T.small (by norm_num)) f hf
  have h' : 1 ≤ 4*(1-penalty d T.depth T.ε)^2 := by
    nlinarith [T.small,sq_nonneg (1/2-penalty d T.depth T.ε)]
  have hv : 0 ≤ Ordered.variance (iid n p) q f := square _ _ _
  linarith only [mul_le_mul_of_nonneg_right h' hv,h]

theorem pinned_cost (hp : 0 < (p:ℝ)) (ho : connectedOrder e)
    (f : Obs n Bool U) (hf : plain f) :
    Ordered.variance (iid n p) q (restricted k f) ≤
      4 * factor p V * Ordered.energy (iid n p) q
      (fun i => restricted k (grant e i)) (restricted k f) := by
  refine (ordered_cost p q T _ (plain_restriction hf k)).trans ?_
  rw [mul_assoc]
  have h := allowed_order (U:=U) ho
  refine mul_le_mul_of_nonneg_left (compare_rules p q hp T.success (test_blind p q T)
    (fun i x => h.1 i (force x k)) (quiet h.2.1 k) (restricted k f) T.size T.overlap ?_)
    (by norm_num)
  intro i x hi hne
  have hi' : k ≤ i.val := le_of_not_gt fun hl => hne (congrArg f (ignore x true hl))
  obtain ⟨hm,hw,he⟩ := T.enter i hi' x hi
  exact ⟨hm,connection ho hw he⟩

theorem full_cost (hp : 0 < (p:ℝ)) (ho : connectedOrder e) (hk : k ≤ n)
    (f : Obs n Bool U) (hf : plain f) :
    (p:ℝ)^k * Ordered.variance (iid n p) q f ≤
      2 * (k + 4 * factor p V) * Ordered.energy (iid n p) q (grant e) f :=
  unpin p q (allowed_order ho) hk f (by unfold factor; positivity) (pinned_cost p q T hp ho f hf)

#print axioms ordered_cost
#print axioms pinned_cost
#print axioms full_cost
end
end Unpin
