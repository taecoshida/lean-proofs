module
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.UnitaryGroup
/-
PHYSICS-NOGO-C01-LEAN-001 R1 — statement file.

* `T1Statement` is the frozen theorem T1 as a `Prop`.  IT IS NOT PROVED IN THIS PROJECT.
* `T1Statement_of_isKS_Gamma` proves that a Kochen–Specker coloring of the group
  `Γ = SO₃(ℤ[1/6])` gives T1 (the direction of Lemma 3.1 that the proof of T1 uses).
-/
@[expose] public section


open Matrix
open scoped LinearAlgebra.Projectivization

namespace KSProbe

/-! ## The frozen theorem T1 -/

/-- Rational directions: points of `ℙ²(ℚ)` (Definition 2.1). -/
abbrev Dir := ℙ ℚ (Fin 3 → ℚ)

/-- An integer vector is primitive if only units divide all coordinates. -/
def Primitive (v : Fin 3 → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d

/-- `S₃(6)`: directions spanned by a primitive integer vector of norm `2^a 3^b`
(Definition 2.2). -/
def S36 : Set Dir :=
  {p | ∃ (v : Fin 3 → ℤ) (hv : (fun i => (v i : ℚ)) ≠ 0), Primitive v ∧
      p = Projectivization.mk ℚ (fun i => (v i : ℚ)) hv ∧ ∃ a b : ℕ, v ⬝ᵥ v = 2 ^ a * 3 ^ b}

/-- T1: there is a map `c : S₃(6) → {0,1}` with sum `1` on every triple of pairwise
orthogonal directions of `S₃(6)` (Definitions 2.3, 2.4, Theorem 2.5).
Only the statement is given here. -/
def T1Statement : Prop :=
  ∃ c : S36 → Fin 2, ∀ u v w : S36,
    Projectivization.orthogonal u.1 v.1 → Projectivization.orthogonal u.1 w.1 →
    Projectivization.orthogonal v.1 w.1 →
    (c u : ℕ) + (c v : ℕ) + (c w : ℕ) = 1

/-! ## Colorings of groups -/

section Group
variable {G : Type*} [Group G]

/-- Elements of order two. -/
def IsInvol (r : G) : Prop := r ≠ 1 ∧ r * r = 1

/-- Kochen–Specker coloring of a subgroup `H` (Definition 3.2).  The values of `f` outside
the involutions of `H` are irrelevant.  See `isKS_iff_kleinFour` for the formulation with
Klein four-subgroups. -/
def IsKS (H : Subgroup G) (f : G → Bool) : Prop :=
  ∀ r s, r ∈ H → s ∈ H → IsInvol r → IsInvol s → r ≠ s → r * s = s * r →
    (f r).toNat + (f s).toNat + (f (r * s)).toNat = 1

theorem IsInvol.mul {r s : G} (hr : IsInvol r) (hs : IsInvol s) (hne : r ≠ s)
    (hc : r * s = s * r) : IsInvol (r * s) := by
  refine ⟨fun h => hne ?_, ?_⟩
  · have : r * s = r * r := by rw [h, hr.2]
    exact (mul_left_cancel this).symm
  · calc r * s * (r * s) = r * (s * r) * s := by group
      _ = r * (r * s) * s := by rw [hc]
      _ = (r * r) * (s * s) := by group
      _ = 1 := by rw [hr.2, hs.2, one_mul]

theorem comm_of_sq {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b * (a * b) = 1) :
    a * b = b * a := by
  have h : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left hab
  rw [h, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hb]

theorem IsInvol.conj {r : G} (hr : IsInvol r) (g : G) : IsInvol (g * r * g⁻¹) := by
  refine ⟨fun h => hr.1 ?_, ?_⟩
  · have := congrArg (fun x => g⁻¹ * x * g) h
    simpa [mul_assoc] using this
  · calc g * r * g⁻¹ * (g * r * g⁻¹) = g * (r * r) * g⁻¹ := by group
      _ = 1 := by rw [hr.2]; group

theorem isInvol_conj_iff {r g : G} : IsInvol (g * r * g⁻¹) ↔ IsInvol r := by
  refine ⟨fun h => ?_, fun h => h.conj g⟩
  have := h.conj g⁻¹
  simpa [mul_assoc] using this

theorem toNat_sum_eq_one_iff (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = 1 ↔
      (a = true ∧ b = false ∧ c = false) ∨ (a = false ∧ b = true ∧ c = false) ∨
      (a = false ∧ b = false ∧ c = true) := by
  revert a b c; decide

/-- The group `{1, r, s, rs}`. -/
def fourGroup (r s : G) (hr : r * r = 1) (hs : s * s = 1) (hc : r * s = s * r) :
    Subgroup G where
  carrier := {1, r, s, r * s}
  one_mem' := by simp
  mul_mem' := by
    have h1 : r * (r * s) = s := by rw [← mul_assoc, hr, one_mul]
    have h2 : s * (r * s) = r := by rw [hc, ← mul_assoc, hs, one_mul]
    have h3 : r * s * r = s := by rw [hc, mul_assoc, hr, mul_one]
    have h4 : r * s * s = r := by rw [mul_assoc, hs, mul_one]
    have h5 : r * s * (r * s) = 1 := by rw [← mul_assoc, h3, hs]
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [hr, hs, h1, h2, h3, h4, h5, ← hc]
  inv_mem' := by
    have h5 : r * s * (r * s) = 1 := by
      calc r * s * (r * s) = r * (s * r) * s := by group
        _ = (r * r) * (s * s) := by rw [← hc]; group
        _ = 1 := by rw [hr, hs, one_mul]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · rw [inv_eq_of_mul_eq_one_left hr]; simp
    · rw [inv_eq_of_mul_eq_one_left hs]; simp
    · rw [inv_eq_of_mul_eq_one_left h5]; simp

/-- `IsKS` is the condition of Definition 3.2: in every Klein four-subgroup of `H` exactly
one of the three involutions has the value `1`. -/
theorem isKS_iff_kleinFour (H : Subgroup G) (f : G → Bool) :
    IsKS H f ↔ ∀ V : Subgroup G, V ≤ H → IsKleinFour V →
      ∃! r, r ∈ V ∧ r ≠ 1 ∧ f r = true := by
  classical
  constructor
  · intro hf V hV hK
    have hsq : ∀ x ∈ V, x * x = 1 := fun x hx => by
      have := IsKleinFour.mul_self (⟨x, hx⟩ : V)
      exact congrArg Subtype.val this
    have hcard : Nat.card V = 4 := hK.card_four
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype V := Fintype.ofFinite V
    have hcard' : Fintype.card V = 4 := by rw [← Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨r, hr1⟩ : ∃ r : V, r ≠ 1 :=
      Fintype.exists_ne_of_one_lt_card (by omega) 1
    obtain ⟨s, hs1, hsr⟩ : ∃ s : V, s ≠ 1 ∧ s ≠ r := by
      by_contra hcon
      push Not at hcon
      have : (Finset.univ : Finset V) ⊆ {1, r} := fun x _ => by
        by_cases hx : x = 1
        · simp [hx]
        · simp [hcon x hx]
      have := (Finset.card_le_card this).trans Finset.card_le_two
      simp [hcard'] at this
    have hsr' : r ≠ s := hsr.symm
    have hrs1 : r * s ≠ 1 := fun h => hsr' (by
      have h2 := IsKleinFour.mul_self r
      exact mul_left_cancel (h2.trans h.symm))
    have hall : ∀ x : V, x = 1 ∨ x = r ∨ x = s ∨ x = r * s := by
      have h4 : ({1, r, s, r * s} : Finset V) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard']
        have a1 : r ≠ r * s := fun h => hs1 (by simpa using h.symm)
        have a2 : s ≠ r * s := fun h => hr1 (by simpa using h.symm)
        rw [Finset.card_insert_of_notMem (by simp [hr1.symm, hs1.symm, hrs1.symm]),
          Finset.card_insert_of_notMem (by simp [hsr', a1]),
          Finset.card_insert_of_notMem (by simp [a2]), Finset.card_singleton]
      intro x
      have := Finset.mem_univ x
      rw [← h4] at this
      simpa using this
    have hr0 : IsInvol (r : G) := ⟨by simpa using hr1, hsq _ r.2⟩
    have hs0 : IsInvol (s : G) := ⟨by simpa using hs1, hsq _ s.2⟩
    have hne : (r : G) ≠ s := fun h => hsr' (Subtype.ext h)
    have hc : (r : G) * s = s * r := by
      exact comm_of_sq hr0.2 hs0.2 (hsq _ (V.mul_mem r.2 s.2))
    have hsum := hf r s (hV r.2) (hV s.2) hr0 hs0 hne hc
    have hrs0 := hr0.mul hs0 hne hc
    have key : ∀ x ∈ V, x ≠ 1 → x = (r : G) ∨ x = s ∨ x = (r : G) * s := by
      intro x hx hx1
      rcases hall ⟨x, hx⟩ with h | h | h | h
      · exact absurd (congrArg Subtype.val h) hx1
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    rcases (toNat_sum_eq_one_iff _ _ _).1 hsum with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨r, ⟨r.2, hr0.1, h1⟩, fun y ⟨hy, hy1, hfy⟩ => ?_⟩
      rcases key y hy hy1 with rfl | rfl | rfl
      · rfl
      · simp [h2] at hfy
      · simp [h3] at hfy
    · refine ⟨s, ⟨s.2, hs0.1, h2⟩, fun y ⟨hy, hy1, hfy⟩ => ?_⟩
      rcases key y hy hy1 with rfl | rfl | rfl
      · simp [h1] at hfy
      · rfl
      · simp [h3] at hfy
    · refine ⟨r * s, ⟨V.mul_mem r.2 s.2, hrs0.1, h3⟩, fun y ⟨hy, hy1, hfy⟩ => ?_⟩
      rcases key y hy hy1 with rfl | rfl | rfl
      · simp [h1] at hfy
      · simp [h2] at hfy
      · rfl
  · intro hf r s hrH hsH hr hs hne hc
    let V := fourGroup r s hr.2 hs.2 hc
    have hrs := hr.mul hs hne hc
    have hmem : ∀ x, x ∈ V ↔ x = 1 ∨ x = r ∨ x = s ∨ x = r * s := fun x => Iff.rfl
    have hVH : V ≤ H := by
      intro x hx
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
      exacts [H.one_mem, hrH, hsH, H.mul_mem hrH hsH]
    have a1 : r ≠ r * s := fun h => hs.1 (by simpa using h.symm)
    have a2 : s ≠ r * s := fun h => hr.1 (by simpa using h.symm)
    have hcard : Nat.card V = 4 := by
      have : ((V : Set G)) = (({1, r, s, r * s} : Finset G) : Set G) := by
        ext x; simp [hmem]
      change Nat.card ((V : Set G)) = 4
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (by simp [hr.1.symm, hs.1.symm, hrs.1.symm]),
        Finset.card_insert_of_notMem (by simp [hne, a1]),
        Finset.card_insert_of_notMem (by simp [a2]), Finset.card_singleton]
    have hK : IsKleinFour V := by
      refine ⟨hcard, ?_⟩
      have : Nontrivial V := ⟨⟨⟨r, (hmem r).2 (by simp)⟩, 1, fun h => hr.1
        (congrArg Subtype.val h)⟩⟩
      refine (Monoid.exponent_eq_prime_iff Nat.prime_two).2 ?_
      rintro ⟨x, hx⟩ hx1
      refine orderOf_eq_prime (Subtype.ext ?_) hx1
      change x ^ 2 = 1
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl <;> simp only [pow_two, hr.2, hs.2, hrs.2,
        mul_one]
    obtain ⟨x, ⟨hx, hx1, hfx⟩, huniq⟩ := hf V hVH hK
    have ur := fun h => huniq r ⟨(hmem r).2 (by simp), hr.1, h⟩
    have us := fun h => huniq s ⟨(hmem s).2 (by simp), hs.1, h⟩
    have urs := fun h => huniq (r * s) ⟨(hmem _).2 (by simp), hrs.1, h⟩
    rw [toNat_sum_eq_one_iff]
    rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx1
    · refine Or.inl ⟨hfx, ?_, ?_⟩ <;> rw [← Bool.not_eq_true] <;> intro h
      exacts [hne (us h).symm, a1 (urs h).symm]
    · refine Or.inr (Or.inl ⟨?_, hfx, ?_⟩) <;> rw [← Bool.not_eq_true] <;> intro h
      exacts [hne (ur h), a2 (urs h).symm]
    · refine Or.inr (Or.inr ⟨?_, ?_, hfx⟩) <;> rw [← Bool.not_eq_true] <;> intro h
      exacts [a1 (ur h), a2 (us h)]

end Group

/-! ## Rotations and the group `Γ` -/

/-- `SO₃(ℚ)`. -/
abbrev SO3 := ↥(specialOrthogonalGroup (Fin 3) ℚ)

/-- The matrix `R_v = (2/|v|²) v vᵀ - 1`. -/
def rotM (v : Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  (2 / (v ⬝ᵥ v)) • vecMulVec v v - 1

theorem dot_self_ne_zero {v : Fin 3 → ℚ} (hv : v ≠ 0) : v ⬝ᵥ v ≠ 0 :=
  fun h => hv (dotProduct_self_eq_zero.1 h)

theorem rotM_transpose (v : Fin 3 → ℚ) : (rotM v)ᵀ = rotM v := by
  ext i j; simp [rotM, vecMulVec_apply, mul_comm, Matrix.one_apply, eq_comm]

theorem rotM_mul_self {v : Fin 3 → ℚ} (hv : v ≠ 0) : rotM v * rotM v = 1 := by
  have h := dot_self_ne_zero hv
  have e : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [rotM, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, e, smul_smul, one_mul,
    mul_one]
  have : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v) * (v ⬝ᵥ v)) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
    field_simp; norm_num
  rw [smul_sub, smul_smul, this, add_smul]; abel

theorem rotM_det {v : Fin 3 → ℚ} (hv : v ≠ 0) : (rotM v).det = 1 := by
  have h := dot_self_ne_zero hv
  have h' : 2 / (v ⬝ᵥ v) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) = 2 := by
    have : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = v ⬝ᵥ v := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [this, div_mul_cancel₀ _ h]
  rw [Matrix.det_fin_three]
  unfold rotM
  generalize 2 / (v ⬝ᵥ v) = t at h'
  simp [vecMulVec_apply]
  linear_combination h'

/-- The rotation `R_v` through the angle `π` about `v`, as an element of `SO₃(ℚ)`. -/
def rot (v : Fin 3 → ℚ) (hv : v ≠ 0) : SO3 :=
  ⟨rotM v, by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, rotM_det hv⟩
    change rotM v * (rotM v)ᵀ = 1
    rw [rotM_transpose, rotM_mul_self hv]⟩

theorem SO3.transpose_mul (g : SO3) : (g : Matrix (Fin 3) (Fin 3) ℚ)ᵀ * g.1 = 1 := by
  have := (mem_orthogonalGroup_iff' (Fin 3) ℚ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem SO3.mul_transpose (g : SO3) : (g : Matrix (Fin 3) (Fin 3) ℚ) * g.1ᵀ = 1 := by
  have := (mem_orthogonalGroup_iff (Fin 3) ℚ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem SO3.coe_inv (g : SO3) : ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = g.1ᵀ := rfl

/-- The elements of `SO₃(ℚ)` with entries in a subring of `ℚ`. -/
def entriesIn (S : Subring ℚ) : Subgroup SO3 where
  carrier := {g | ∀ i j, g.1 i j ∈ S}
  one_mem' := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply, h]
  mul_mem' := by
    intro a b ha hb i j
    change (a.1 * b.1) i j ∈ S
    rw [Matrix.mul_apply]
    exact S.sum_mem fun k _ => S.mul_mem (ha i k) (hb k j)
  inv_mem' := by
    intro a ha i j
    rw [SO3.coe_inv]
    exact ha j i

/-- `ℤ[1/6]` as a subring of `ℚ`. -/
def Z6 : Subring ℚ where
  carrier := {q | ∃ (n : ℕ) (k : ℤ), q * 6 ^ n = k}
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨n, k, h⟩ ⟨m, l, h'⟩
    exact ⟨n + m, k * l, by push_cast; rw [← h, ← h']; ring⟩
  add_mem' := by
    rintro a b ⟨n, k, h⟩ ⟨m, l, h'⟩
    exact ⟨n + m, k * 6 ^ m + l * 6 ^ n, by push_cast; rw [← h, ← h']; ring⟩
  neg_mem' := by
    rintro a ⟨n, k, h⟩
    exact ⟨n, -k, by push_cast; rw [← h]; ring⟩

/-- `Γ = SO₃(ℤ[1/6])`. -/
def Gam : Subgroup SO3 := entriesIn Z6

/-! ## From a coloring of `Γ` to T1 -/

theorem rot_isInvol {v : Fin 3 → ℚ} (hv : v ≠ 0) : IsInvol (rot v hv) := by
  refine ⟨fun h => ?_, Subtype.ext (rotM_mul_self hv)⟩
  have h1 : rotM v = 1 := congrArg Subtype.val h
  have ht := congrArg Matrix.trace h1
  have h' := dot_self_ne_zero hv
  have : (rotM v).trace = -1 := by
    rw [rotM, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
      div_mul_cancel₀ _ h']
    simp; norm_num
  rw [this] at ht
  simp at ht
  norm_num at ht

/-- `R_v` depends only on the direction. -/
theorem rotM_smul (v : Fin 3 → ℚ) {t : ℚ} (ht : t ≠ 0) : rotM (t • v) = rotM v := by
  unfold rotM
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, dotProduct_smul, smul_dotProduct,
    Pi.smul_apply, smul_eq_mul]
  by_cases h : v ⬝ᵥ v = 0
  · simp [h]
  · field_simp

/-- For pairwise orthogonal `u, v, w`: `R_u R_v = R_w`. -/
theorem rotM_mul {u v w : Fin 3 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ⬝ᵥ v = 0) (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) :
    rotM u * rotM v = rotM w := by
  have hu' := dot_self_ne_zero hu
  have hv' := dot_self_ne_zero hv
  have hw' := dot_self_ne_zero hw
  -- completeness: P_u + P_v + P_w = 1
  let A : Matrix (Fin 3) (Fin 3) ℚ :=
    of ![(u ⬝ᵥ u)⁻¹ • u, (v ⬝ᵥ v)⁻¹ • v, (w ⬝ᵥ w)⁻¹ • w]
  let B : Matrix (Fin 3) (Fin 3) ℚ := of ![u, v, w]
  have hAB : A * Bᵀ = 1 := by
    ext i j
    have : (A * Bᵀ) i j = (![(u ⬝ᵥ u)⁻¹ • u, (v ⬝ᵥ v)⁻¹ • v, (w ⬝ᵥ w)⁻¹ • w] i) ⬝ᵥ
        (![u, v, w] j) := rfl
    rw [this]
    fin_cases i <;> fin_cases j <;>
      simp [huv, huw, hvw, dotProduct_comm v u, dotProduct_comm w u,
        dotProduct_comm w v, hu', hv', hw']
  have hBA : Bᵀ * A = 1 := mul_eq_one_comm.1 hAB
  have hc : (u ⬝ᵥ u)⁻¹ • vecMulVec u u + (v ⬝ᵥ v)⁻¹ • vecMulVec v v
      + (w ⬝ᵥ w)⁻¹ • vecMulVec w w = 1 := by
    rw [← hBA]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, A, B, vecMulVec_apply]
    ring
  have h0 : vecMulVec u u * vecMulVec v v = 0 := by
    rw [vecMulVec_mul_vecMulVec, huv]; simp
  have e : rotM u * rotM v = 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u
      - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
    simp only [rotM, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h0, smul_zero, one_mul,
      mul_one]
    module
  rw [e, rotM]
  have h2 : (2 / (w ⬝ᵥ w)) • vecMulVec w w = (2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
      - (2 / (u ⬝ᵥ u)) • vecMulVec u u - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
    rw [← hc]
    simp only [smul_add, smul_smul, div_eq_mul_inv]
    abel
  rw [h2, two_smul]; abel

/-- Lemma 3.1(a), one direction: directions of `S₃(6)` give elements of `Γ`. -/
theorem rot_mem_Gam (p : Dir) (hp : p ∈ S36) : rot p.rep p.rep_ne_zero ∈ Gam := by
  obtain ⟨v, hv, -, rfl, a, b, hab⟩ := hp
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℚ _ hv
  intro i j
  change rotM _ i j ∈ Z6
  rw [← ht]
  have : rotM (t • fun i => (v i : ℚ)) = rotM (fun i => (v i : ℚ)) :=
    rotM_smul _ t.ne_zero
  rw [this]
  have hn : (fun i => (v i : ℚ)) ⬝ᵥ (fun i => (v i : ℚ)) = 2 ^ a * 3 ^ b := by
    have := congrArg (Int.cast : ℤ → ℚ) hab
    simpa [dotProduct] using this
  refine Z6.sub_mem ?_ ?_
  · refine ⟨a + b, 2 * (v i * v j) * (3 ^ a * 2 ^ b), ?_⟩
    simp only [Matrix.smul_apply, vecMulVec_apply, hn, smul_eq_mul]
    have : (6 : ℚ) = 2 * 3 := by norm_num
    rw [this]
    push_cast
    rw [mul_pow, pow_add, pow_add]
    field_simp
  · by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply, h]

/-- A Kochen–Specker coloring of `Γ` gives T1.  This is the implication used in Section 6
of the manuscript.  The hypothesis is NOT proved unconditionally in this project. -/
theorem T1Statement_of_isKS_Gam (h : ∃ f, IsKS Gam f) : T1Statement := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun p => if f (rot p.1.rep p.1.rep_ne_zero) then 1 else 0, ?_⟩
  intro u v w huv huw hvw
  have key : ∀ p q : Dir, Projectivization.orthogonal p q → p.rep ⬝ᵥ q.rep = 0 := by
    intro p q h
    rw [← p.mk_rep, ← q.mk_rep] at h
    exact (Projectivization.orthogonal_mk _ _).1 h
  have h1 := key _ _ huv
  have h2 := key _ _ huw
  have h3 := key _ _ hvw
  have hu := u.1.rep_ne_zero
  have hv := v.1.rep_ne_zero
  have hw := w.1.rep_ne_zero
  have m1 : rot _ hu * rot _ hv = rot _ hw := Subtype.ext (rotM_mul hu hv hw h1 h2 h3)
  have m2 : rot _ hv * rot _ hu = rot _ hw :=
    Subtype.ext (rotM_mul hv hu hw (by rw [dotProduct_comm]; exact h1) h3 h2)
  have hne : rot _ hu ≠ rot _ hv := by
    intro h
    have := (rot_isInvol hw).1
    rw [← m1, h] at this
    exact this (rot_isInvol hv).2
  have := hf _ _ (rot_mem_Gam _ u.2) (rot_mem_Gam _ v.2) (rot_isInvol hu) (rot_isInvol hv) hne
    (m1.trans m2.symm)
  rw [m1] at this
  change ((if f (rot _ hu) then 1 else 0 : Fin 2) : ℕ) + ((if f (rot _ hv) then 1 else 0 : Fin 2)
    : ℕ) + ((if f (rot _ hw) then 1 else 0 : Fin 2) : ℕ) = 1
  revert this
  generalize f (rot _ hu) = x
  generalize f (rot _ hv) = y
  generalize f (rot _ hw) = z
  clear * -
  revert x y z
  decide

end KSProbe
