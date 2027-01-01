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

end
end VertexCounting
#print axioms VertexCounting.h_upper
