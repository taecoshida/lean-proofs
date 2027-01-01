module

public import Ratio
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
Version 3 of 2612.07427, Theorem 1.1. The quotient is by homotopy equivalence of
geometric realizations. The classical comparison with simplicial homology and the
Dedekind estimate are explicit inputs to the reduction, not declarations of axioms.
-/
open Filter Topology Asymptotics
namespace VertexCounting
noncomputable section

/-- Barycentric realization with the subspace topology. -/
def points {n : ℕ} (X : OnVertices n) : Set (Fin n → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
    ∃ F ∈ X.val, ∀ v, v ∉ F → p v = 0}

def htRel (n : ℕ) : Setoid (OnVertices n) where
  r X Y := Nonempty (ContinuousMap.HomotopyEquiv (points X) (points Y))
  iseqv := {
    refl := fun X => ⟨ContinuousMap.HomotopyEquiv.refl (points X)⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

def ht {n : ℕ} (X : OnVertices n) := Quotient.mk (htRel n) X

def h (n : ℕ) := (Set.range (ht (n := n))).ncard

abbrev Antis (n : ℕ) := {A : Set (Finset (Fin n)) // IsAntichain (· ≤ ·) A}

def dedekind (n : ℕ) := Nat.card (Antis n)

def facets {n : ℕ} (X : OnVertices n) : Antis n :=
  ⟨{F | Maximal (· ∈ X.val) F}, by
    intro F hF G hG hne hle
    exact hne (le_antisymm hle (hF.2 hG.1 hle))⟩

theorem face_iff {n : ℕ} (X : OnVertices n) (F : Finset (Fin n)) :
    F ∈ X.val ↔ ∃ G ∈ (facets X).val, F ≤ G := by
  constructor
  · intro hF
    obtain ⟨G, le, hG⟩ := X.val.toFinite.exists_le_maximal hF
    exact ⟨G, hG, le⟩
  · rintro ⟨G, hG, le⟩
    exact X.property.1 G hG.1 F le

theorem facets_injective (n : ℕ) : Function.Injective (facets (n := n)) := by
  intro X Y e
  apply Subtype.ext
  ext F
  rw [face_iff X, face_iff Y, e]

theorem h_upper (n : ℕ) : h n ≤ dedekind n := by
  let toImage : OnVertices n → Set.range (ht (n := n)) := fun X => ⟨ht X, X, rfl⟩
  have hs : Function.Surjective toImage := by
    rintro ⟨_, X, rfl⟩
    exact ⟨X, rfl⟩
  unfold h dedekind
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective toImage hs).trans
    (Nat.card_le_card_of_injective _ (facets_injective n))

def OrderInvariant : Prop :=
  ∀ (n : ℕ), 27 ≤ n → ∀ X Y : OnVertices n,
    ContinuousMap.HomotopyEquiv (points X) (points Y) → order X = order Y

theorem h_lower (hi : OrderInvariant) (n : ℕ) (hn : 27 ≤ n) :
    2 ^ capacity n ≤ h n := by
  apply count_lower hn ht
  intro X Y e
  obtain ⟨f⟩ := Quotient.exact (s := htRel n) e
  exact hi n hn X Y f

theorem finite_lower (hi : OrderInvariant) {n : ℕ} (hn : 27 ≤ n) :
    (capacity n : ℝ) ≤ bits (h n) := bits_lower (h_lower hi n hn)

def Kleitman : Prop :=
  Tendsto (fun n => bits (dedekind n) / central n) atTop (𝓝 1)

def normalized (n : ℕ) := bits (h n) / central n

theorem upper_transfer (hk : Kleitman) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n in atTop, normalized n < c := by
  unfold Kleitman at hk
  filter_upwards [hk.eventually (gt_mem_nhds hc)] with n hn
  have hx : 0 < h n := by
    let X : OnVertices n := ⟨Set.univ, fun _ _ _ _ => trivial, fun _ => trivial⟩
    exact (Set.ncard_pos (Set.finite_range (ht (n := n)))).mpr ⟨ht X, X, rfl⟩
  have he : Real.log (h n) ≤ Real.log (dedekind n) :=
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h_upper n)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right he (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (central_pos n).le) hn

theorem bounds (hi : OrderInvariant) (hk : Kleitman) :
    3 / 2^15 ≤ liminf normalized atTop ∧
    liminf normalized atTop ≤ limsup normalized atTop ∧
    limsup normalized atTop ≤ 1 := by
  have up : IsBoundedUnder (· ≤ ·) atTop normalized :=
    ⟨2, eventually_map.mpr ((upper_transfer hk (c := 2) (by norm_num)).mono fun _ e => e.le)⟩
  have lo : IsBoundedUnder (· ≥ ·) atTop normalized :=
    ⟨0, eventually_map.mpr ((eventual_lower (h_lower hi) (c := 0) (by norm_num)).mono fun _ e => e.le)⟩
  refine ⟨?_, liminf_le_limsup up lo, ?_⟩
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨a, ha, hb⟩ := exists_between hc
    exact lt_of_lt_of_le ha (le_liminf_of_le up.isCoboundedUnder_ge
      ((eventual_lower (h_lower hi) hb).mono fun _ e => e.le))
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨a, ha, hb⟩ := exists_between hc
    exact lt_of_le_of_lt (limsup_le_of_le lo.isCoboundedUnder_le
      ((upper_transfer hk ha).mono fun _ e => e.le)) hb

theorem logarithmic_order (hi : OrderInvariant) (hk : Kleitman) :
    (fun n => bits (h n)) =Θ[atTop] central := by
  have both : ∀ᶠ n in atTop,
      (1 / 32768 : ℝ) * central n < bits (h n) ∧ bits (h n) < 2 * central n := by
    filter_upwards [eventual_lower (h_lower hi) (c := 1 / 32768) (by norm_num),
      upper_transfer hk (c := 2) (by norm_num)] with n hl hu
    exact ⟨(lt_div_iff₀ (central_pos n)).mp hl, (div_lt_iff₀ (central_pos n)).mp hu⟩
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [both] with n h'
    have hp := central_pos n
    have hb : 0 ≤ bits (h n) := by linarith [h'.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    exact h'.2.le
  · apply IsBigO.of_bound 32768
    filter_upwards [both] with n h'
    have hp := central_pos n
    have hb : 0 ≤ bits (h n) := by linarith [h'.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    linarith [h'.1]

end
end VertexCounting
#print axioms VertexCounting.h_upper
#print axioms VertexCounting.finite_lower
#print axioms VertexCounting.bounds
#print axioms VertexCounting.logarithmic_order
