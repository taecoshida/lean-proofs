module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Simplicial homology of a complex with a full skeleton

The chain groups are groups of integer functions on finite sets of vertices. For a complex that
contains all sets of at most `d` vertices, the homology in the interesting degree is presented by
generators and relations: the generators are the `d`-sets that avoid the least vertex.
-/

open Finset

namespace HomotopyTypes

set_option linter.unusedSectionVars false

variable {V : Type} [LinearOrder V] [Fintype V]

/-- The sign `(-1) ^ i`, where `i` is the number of elements of `G` smaller than `v`. -/
def incidence (v : V) (G : Finset V) : ℤ := (-1) ^ (G.filter (· < v)).card

/-- The simplicial boundary. The coefficient of `∂ f` at `G` is the signed sum of the coefficients
of `f` at the sets `G ∪ {v}` with `v ∉ G`. -/
def boundary : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun f G := ∑ v ∈ Gᶜ, incidence v G * f (insert v G)
  map_add' f g := by ext G; simp [mul_add, sum_add_distrib]
  map_smul' c f := by ext G; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun _ _ => by ring

/-- Chains supported on the members of `T` with `k` vertices. -/
def chains (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) where
  carrier := {f | ∀ G, f G ≠ 0 → G ∈ T ∧ G.card = k}
  zero_mem' := fun G h => absurd rfl h
  add_mem' := fun {f g} hf hg G h => by
    by_cases h0 : f G = 0
    · exact hg G (by simpa [h0] using h)
    · exact hf G h0
  smul_mem' := fun c f hf G h => hf G fun h0 => h (by simp [h0])

/-- Cycles supported on the members of `T` with `k` vertices. -/
def cycles (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) :=
  chains T k ⊓ LinearMap.ker boundary

/-- The reduced homology of `T` in degree `k - 1`: cycles on faces with `k` vertices, modulo
boundaries of chains on faces with `k + 1` vertices. -/
abbrev Homology (T : Set (Finset V)) (k : ℕ) : Type _ :=
  cycles T k ⧸ ((chains T (k + 1)).map boundary).comap (cycles T k).subtype

theorem boundary_apply (f : Finset V → ℤ) (G : Finset V) :
    boundary f G = ∑ v ∈ Gᶜ, incidence v G * f (insert v G) := rfl

theorem incidence_insert {v w : V} {G : Finset V} (hv : v ∉ G) :
    incidence w (insert v G) = (if v < w then -1 else 1) * incidence w G := by
  unfold incidence
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hv]), pow_succ]; ring
  · ring

theorem boundary_boundary (f : Finset V → ℤ) : boundary (boundary f) = 0 := by
  ext G
  let a : V → V → ℤ := fun v w =>
    if v = w then 0 else incidence v G * incidence w (insert v G) * f (insert w (insert v G))
  have h1 : boundary (boundary f) G = ∑ v ∈ Gᶜ, ∑ w ∈ Gᶜ, a v w := by
    rw [boundary_apply]
    refine sum_congr rfl fun v hv => ?_
    rw [boundary_apply, mul_sum]
    have : Gᶜ = insert v (insert v G)ᶜ := by
      ext x; simp only [mem_compl, mem_insert, not_or]
      by_cases hx : x = v
      · subst hx; simpa using hv
      · simp [hx]
    rw [this, sum_insert (by simp)]
    simp only [a, ite_true, zero_add]
    refine sum_congr rfl fun w hw => ?_
    have : v ≠ w := by rintro rfl; simp at hw
    rw [ite_eq_right this]; ring
  have h2 : ∑ v ∈ Gᶜ, ∑ w ∈ Gᶜ, a v w = -∑ v ∈ Gᶜ, ∑ w ∈ Gᶜ, a v w := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w hw => ?_
    simp only [a]
    by_cases h : v = w
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), incidence_insert (mem_compl.mp hw),
        incidence_insert (mem_compl.mp hv), Finset.insert_comm]
      rcases lt_or_gt_of_ne h with h | h
      · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
  rw [h1]
  have := h2
  simp only [Pi.zero_apply]
  omega

/-- The elementary chain of a set. -/
def cell (F : Finset V) : Finset V → ℤ := Pi.single F 1

theorem boundary_cell_apply (F G : Finset V) :
    boundary (cell F) G = ∑ v ∈ F, if F.erase v = G then incidence v G else 0 := by
  rw [boundary_apply]
  have h1 : ∀ v ∈ Gᶜ, incidence v G * cell F (insert v G) =
      if v ∈ F ∧ F.erase v = G then incidence v G else 0 := by
    intro v hv
    have : (insert v G = F) ↔ (v ∈ F ∧ F.erase v = G) := by
      constructor
      · rintro rfl; exact ⟨mem_insert_self _ _, erase_insert (mem_compl.mp hv)⟩
      · rintro ⟨h, rfl⟩; exact insert_erase h
    unfold cell
    rw [Pi.single_apply]
    by_cases h : insert v G = F
    · rw [ite_eq_left h, ite_eq_left (this.mp h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt this.mpr h), mul_zero]
  rw [sum_congr rfl h1]
  symm
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_filter, mem_compl]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨by simp, h, rfl⟩
  · rintro ⟨-, h⟩; exact h

theorem eq_sum_cell (f : Finset V → ℤ) : f = ∑ F, f F • cell F := by
  ext G
  simp [cell, Finset.sum_apply, Pi.single_apply]

section Root
variable [OrderBot V]

theorem incidence_bot (G : Finset V) : incidence ⊥ G = 1 := by
  simp [incidence]

/-- A cycle is determined by its coefficients at the sets that avoid the least vertex. -/
theorem cycle_eq {f : Finset V → ℤ} (hf : boundary f = 0) :
    f = ∑ q ∈ univ.filter (fun q : Finset V => ⊥ ∉ q), f q • boundary (cell (insert ⊥ q)) := by
  let c : Finset V → ℤ := fun G => if ⊥ ∈ G then f (G.erase ⊥) else 0
  have hc : c = ∑ q ∈ univ.filter (fun q : Finset V => ⊥ ∉ q), f q • cell (insert ⊥ q) := by
    ext G
    simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cell, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    split_ifs with h
    · rw [sum_eq_single (G.erase ⊥)]
      · rw [ite_eq_left (insert_erase h).symm]
      · intro q hq hne
        rw [ite_eq_right]
        rintro rfl
        exact hne (erase_insert (mem_filter.mp hq).2).symm
      · intro h'; exact absurd (mem_filter.mpr ⟨mem_univ _, by simp⟩) h'
    · symm
      refine sum_eq_zero fun q _ => ite_eq_right ?_
      rintro rfl
      exact h (mem_insert_self _ _)
  have hb : boundary c = f := by
    ext G
    rw [boundary_apply]
    by_cases h : ⊥ ∈ G
    · have h0 := congrFun hf (G.erase ⊥)
      rw [boundary_apply] at h0
      have hcompl : (G.erase ⊥)ᶜ = insert ⊥ Gᶜ := by
        ext x; simp only [mem_compl, mem_erase, mem_insert, not_and]
        by_cases hx : x = ⊥ <;> simp [hx]
      rw [hcompl, sum_insert (by simp [h]), incidence_bot, one_mul, insert_erase h] at h0
      have : ∑ v ∈ Gᶜ, incidence v G * c (insert v G) =
          -∑ v ∈ Gᶜ, incidence v (G.erase ⊥) * f (insert v (G.erase ⊥)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun v hv => ?_
        have hv0 : v ≠ ⊥ := by rintro rfl; exact mem_compl.mp hv h
        have e1 : incidence v G = - incidence v (G.erase ⊥) := by
          conv_lhs => rw [← insert_erase h]
          rw [incidence_insert (by simp), ite_eq_left (bot_lt_iff_ne_bot.mpr hv0)]; ring
        have e2 : c (insert v G) = f (insert v (G.erase ⊥)) := by
          simp only [c]
          rw [ite_eq_left (mem_insert_of_mem h), erase_insert_of_ne hv0]
        rw [e1, e2]; ring
      rw [this]
      simp only [Pi.zero_apply] at h0
      omega
    · rw [sum_eq_single ⊥]
      · simp only [c]
        rw [incidence_bot, one_mul, ite_eq_left (mem_insert_self _ _), erase_insert h]
      · intro v _ hv
        simp only [c]
        rw [ite_eq_right, mul_zero]
        simp only [mem_insert, not_or]
        exact ⟨Ne.symm hv, h⟩
      · intro h'; exact absurd (mem_compl.mpr h) h'
  conv_lhs => rw [← hb, hc, map_sum]
  simp only [map_smul]

/-- The complex with all sets of at most `d` vertices, the cones over the `d`-sets outside `R`, and
the members of `E`. -/
def complexOf (d : ℕ) (R E : Set (Finset V)) : Set (Finset V) :=
  {G | G.card ≤ d ∨ (∃ q, ⊥ ∉ q ∧ q.card = d ∧ q ∉ R ∧ G = insert ⊥ q) ∨ G ∈ E}

/-- `E` consists of sets of `d + 1` vertices that avoid the least vertex. -/
def IsExtra (d : ℕ) (E : Set (Finset V)) : Prop := ∀ F ∈ E, F.card = d + 1 ∧ ⊥ ∉ F

variable {d : ℕ} {R E : Set (Finset V)}

theorem homology_low {k : ℕ} (hk : k < d) : Subsingleton (Homology (complexOf d R E) k) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : Homology (complexOf d R E) k, x = 0 := by
    intro x
    obtain ⟨⟨f, hf, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change f ∈ _
    rw [cycle_eq hb]
    refine Submodule.sum_mem _ fun q hq => ?_
    by_cases h0 : f q = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
    intro G hG
    have : G = insert ⊥ q := by
      by_contra hne; exact hG (by simp [cell, hne])
    subst this
    have hc := (hf q h0).2
    have : (insert ⊥ q).card = k + 1 := by rw [card_insert_of_notMem (mem_filter.mp hq).2, hc]
    exact ⟨Or.inl (by omega), this⟩
  rw [key x, key y]

theorem card_le (hE : IsExtra d E) {G : Finset V} (h : G ∈ complexOf d R E) : G.card ≤ d + 1 := by
  rcases h with h | ⟨q, h1, h2, -, rfl⟩ | h
  · omega
  · rw [card_insert_of_notMem h1, h2]
  · exact (hE G h).1.le

theorem homology_high (hE : IsExtra d E) {k : ℕ} (hk : d + 1 < k) :
    Subsingleton (Homology (complexOf d R E) k) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : Homology (complexOf d R E) k, x = 0 := by
    intro x
    obtain ⟨⟨f, hf, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have : f = 0 := by
      ext G
      by_contra h
      have := hf G h
      have := card_le hE this.1
      omega
    subst this
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)
  rw [key x, key y]

/-- The signed sum of the values of `g` at the facets of `F`. -/
def facetSum {H : Type*} [AddCommGroup H] (g : Finset V → H) (F : Finset V) : H :=
  ∑ v ∈ F, incidence v (F.erase v) • g (F.erase v)

/-- `g` satisfies the relations given by `R` and `E`. -/
def Satisfies (R E : Set (Finset V)) {H : Type*} [AddCommGroup H] (g : Finset V → H) : Prop :=
  (∀ q, q ∉ R → g q = 0) ∧ ∀ F ∈ E, facetSum g F = 0

theorem facetSum_eq {H : Type*} [AddCommGroup H] (g : Finset V → H) {F : Finset V} (hF : ⊥ ∉ F) :
    ∑ q ∈ univ.filter (fun q : Finset V => ⊥ ∉ q), boundary (cell F) q • g q = facetSum g F := by
  simp only [boundary_cell_apply, sum_smul]
  rw [sum_comm, facetSum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (F.erase v)]
  · simp
  · intro q _ hne; rw [ite_eq_right (Ne.symm hne), zero_smul]
  · intro h; exact absurd (mem_filter.mpr ⟨mem_univ _, fun h' => hF (mem_of_mem_erase h')⟩) h

/-- The homology in degree `d - 1`, computed from generators and relations. Suppose that `φ`
satisfies the relations with values in a product of cyclic groups, that every solution of the
relations is an integer multiple of one element for each factor, with the same coefficients, and
that the coefficient `1` occurs for each factor. -/
theorem homology_iso (hE : IsExtra d E) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d)
    (c : Finset V → ℤ) (j : Finset V → ι)
    (hφ : Satisfies R E fun q => (Pi.single (j q) (c q : ZMod (m (j q))) : ∀ i, ZMod (m i)))
    (hsol : ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), Satisfies R E g →
      ∃ ζ : ι → H, (∀ i, m i • ζ i = 0) ∧ ∀ q, ⊥ ∉ q → q.card = d → g q = c q • ζ (j q))
    (hone : ∀ i, ∃ q ∈ R, j q = i ∧ c q = 1) :
    Nonempty (Homology (complexOf d R E) d ≃+ ∀ i, ZMod (m i)) := by
  let T := complexOf d R E
  let φ : Finset V → ∀ i, ZMod (m i) := fun q => Pi.single (j q) (c q : ZMod (m (j q)))
  let Q := univ.filter (fun q : Finset V => ⊥ ∉ q)
  -- the map on chains
  let Φ : (Finset V → ℤ) →ₗ[ℤ] ∀ i, ZMod (m i) :=
    { toFun := fun f => ∑ q ∈ Q, f q • φ q
      map_add' := fun f g => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun a f => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hΦ : ∀ f, Φ f = ∑ q ∈ Q, f q • φ q := fun _ => rfl
  have hcone : ∀ q, ⊥ ∉ q → Φ (boundary (cell (insert ⊥ q))) = φ q := by
    intro q hq
    rw [hΦ, sum_eq_single q]
    · rw [boundary_cell_apply, sum_eq_single ⊥]
      · rw [erase_insert hq, ite_eq_left rfl, incidence_bot, one_smul]
      · intro v _ hv
        rw [ite_eq_right]
        intro h
        exact hq (h ▸ mem_erase.mpr ⟨Ne.symm hv, mem_insert_self _ _⟩)
      · intro h; exact absurd (mem_insert_self _ _) h
    · intro q' hq' hne
      rw [boundary_cell_apply, sum_eq_zero, zero_smul]
      intro v _
      rw [ite_eq_right]
      intro h
      have hq'' : ⊥ ∉ q' := (mem_filter.mp hq').2
      have hv : v = ⊥ := by
        by_contra hv
        exact hq'' (h ▸ mem_erase.mpr ⟨Ne.symm hv, mem_insert_self _ _⟩)
      subst hv
      exact hne (by rw [← h, erase_insert hq])
    · intro h; exact absurd (show q ∈ Q from mem_filter.mpr ⟨mem_univ q, hq⟩) h
  have hΦb : ∀ f ∈ chains T (d + 1), Φ (boundary f) = 0 := by
    intro f hf
    rw [eq_sum_cell f, map_sum, map_sum]
    refine sum_eq_zero fun F _ => ?_
    rw [map_smul, map_smul]
    by_cases h0 : f F = 0
    · rw [h0, zero_smul]
    obtain ⟨hT, hc⟩ := hf F h0
    rcases hT with h | ⟨q, h1, -, h3, rfl⟩ | h
    · omega
    · rw [hcone q h1, show φ q = 0 from hφ.1 q h3, smul_zero]
    · rw [hΦ, facetSum_eq _ (hE F h).2, show facetSum φ F = 0 from hφ.2 F h, smul_zero]
  -- classes of generators
  have hmemT : ∀ G : Finset V, G.card = d → G ∈ T := fun G h => Or.inl h.le
  let e : Finset V → cycles T d := fun q =>
    if h : ⊥ ∉ q ∧ q.card = d then
      ⟨boundary (cell (insert ⊥ q)), by
        refine ⟨fun G hG => ?_, boundary_boundary _⟩
        rw [boundary_cell_apply] at hG
        obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hG
        have hG' : (insert ⊥ q).erase v = G := by
          by_contra h'; exact hne (ite_eq_right h')
        have : G.card = d := by
          rw [← hG', card_erase_of_mem hv, card_insert_of_notMem h.1, h.2]; rfl
        exact ⟨hmemT G this, this⟩⟩
    else 0
  let B := ((chains T (d + 1)).map boundary).comap (cycles T d).subtype
  let g : Finset V → Homology T d := fun q => B.mkQ (e q)
  have hexp : ∀ x : cycles T d, x = ∑ q ∈ Q, x.1 q • e q := by
    intro x
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [cycle_eq x.2.2]
    refine sum_congr rfl fun q hq => ?_
    rw [Submodule.coe_smul]
    by_cases h0 : x.1 q = 0
    · rw [h0, zero_smul, zero_smul]
    · simp only [e]
      rw [dite_eq_left ⟨(mem_filter.mp hq).2, (x.2.1 q h0).2⟩]
  have hmk : ∀ x : cycles T d, B.mkQ x = ∑ q ∈ Q, x.1 q • g q := by
    intro x
    conv_lhs => rw [hexp x, map_sum]
    exact sum_congr rfl fun q _ => map_smul _ _ _
  have hg : Satisfies R E g := by
    constructor
    · intro q hq
      simp only [g, e]
      split_ifs with h
      · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        refine Submodule.mem_map_of_mem fun G hG => ?_
        have : G = insert ⊥ q := by by_contra hne; exact hG (by simp [cell, hne])
        subst this
        exact ⟨Or.inr (Or.inl ⟨q, h.1, h.2, hq, rfl⟩), by rw [card_insert_of_notMem h.1, h.2]⟩
      · exact map_zero _
    · intro F hF
      have hFc : cell F ∈ chains T (d + 1) := by
        intro G hG
        have : G = F := by by_contra hne; exact hG (by simp [cell, hne])
        subst this
        exact ⟨Or.inr (Or.inr hF), (hE G hF).1⟩
      let x : cycles T d := ⟨boundary (cell F), by
        refine ⟨fun G hG => ?_, boundary_boundary _⟩
        rw [boundary_cell_apply] at hG
        obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hG
        have hG' : F.erase v = G := by by_contra h'; exact hne (ite_eq_right h')
        have : G.card = d := by
          rw [← hG', card_erase_of_mem hv, (hE F hF).1]; rfl
        exact ⟨hmemT G this, this⟩⟩
      have h0 : B.mkQ x = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact Submodule.mem_map_of_mem hFc
      rw [hmk, facetSum_eq g (hE F hF).2] at h0
      exact h0
  obtain ⟨ζ, hζ0, hζ⟩ := hsol _ g hg
  have hB : B ≤ LinearMap.ker (Φ.comp (cycles T d).subtype) := by
    rintro x ⟨f, hf, hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hx]
    exact hΦb f hf
  let Ψ : Homology T d →ₗ[ℤ] ∀ i, ZMod (m i) := B.liftQ (Φ.comp (cycles T d).subtype) hB
  have hΨ : ∀ q, ⊥ ∉ q → q.card = d → Ψ (g q) = φ q := by
    intro q h1 h2
    simp only [Ψ, g, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, e]
    rw [dite_eq_left ⟨h1, h2⟩]
    exact hcone q h1
  have hζΨ : ∀ i, Ψ (ζ i) = Pi.single i 1 := by
    intro i
    obtain ⟨q, hq, rfl, hc⟩ := hone i
    obtain ⟨h1, h2⟩ := hR q hq
    have := hΨ q h1 h2
    rw [hζ q h1 h2, hc, one_smul] at this
    rw [this]
    simp only [φ, hc, Int.cast_one]
  have hspan : ∀ x : Homology T d, ∃ a : ι → ℤ, x = ∑ i, a i • ζ i := by
    intro x
    obtain ⟨y, rfl⟩ := B.mkQ_surjective x
    refine ⟨fun i => ∑ q ∈ Q.filter (fun q => j q = i), y.1 q * c q, ?_⟩
    rw [hmk]
    simp only [sum_smul]
    rw [← sum_fiberwise_of_maps_to (s := Q) (t := univ) (g := j) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    subst hq2
    by_cases h0 : y.1 q = 0
    · rw [h0, zero_mul, zero_smul, zero_smul]
    · rw [hζ q (mem_filter.mp hq1).2 (y.2.1 q h0).2, mul_smul]
  have hval : ∀ (a : ι → ℤ) i, Ψ (∑ k, a k • ζ k) i = (a i : ZMod (m i)) := by
    intro a i
    rw [map_sum, Finset.sum_apply, sum_eq_single i]
    · rw [map_smul, hζΨ, Pi.smul_apply, Pi.single_eq_same]; simp
    · intro k _ hk
      rw [map_smul, hζΨ, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hk), smul_zero]
    · intro h; exact absurd (mem_univ _) h
  refine ⟨(LinearEquiv.ofBijective Ψ ⟨?_, ?_⟩).toAddEquiv⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := hspan x
    refine sum_eq_zero fun i _ => ?_
    have := hval a i
    rw [hx, Pi.zero_apply] at this
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this.symm
    rw [hb, mul_comm, mul_smul, natCast_zsmul, hζ0, smul_zero]
  · intro y
    refine ⟨∑ i, ((y i).cast : ℤ) • ζ i, ?_⟩
    ext i
    rw [hval, ZMod.intCast_zmod_cast]

/-- The top homology vanishes if there are at most as many extra sets as generators and all
rational solutions of the relations are zero. -/
theorem homology_top (hE : IsExtra d E) (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d)
    (hcard : E.ncard ≤ R.ncard)
    (hsol : ∀ (H : Type) [AddCommGroup H] [Module ℚ H] (g : Finset V → H),
      Satisfies R E g → ∀ q, ⊥ ∉ q → q.card = d → g q = 0) :
    Subsingleton (Homology (complexOf d R E) (d + 1)) := by
  classical
  let T := complexOf d R E
  let M : (E → ℚ) →ₗ[ℚ] (R → ℚ) :=
    { toFun := fun f q => ∑ F : E, f F * (boundary (cell F.1) q.1 : ℚ)
      map_add' := fun f g => by ext q; simp [add_mul, sum_add_distrib]
      map_smul' := fun a f => by
        ext q; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc] }
  have hM : ∀ f q, M f q = ∑ F : E, f F * (boundary (cell F.1) q.1 : ℚ) := fun _ _ => rfl
  let u : Finset V → (R → ℚ) := fun q => if h : q ∈ R then Pi.single ⟨q, h⟩ 1 else 0
  have hsurj : LinearMap.range M = ⊤ := by
    let K := LinearMap.range M
    let g : Finset V → (R → ℚ) ⧸ K := fun q => K.mkQ (u q)
    have hg : Satisfies R E g := by
      constructor
      · intro q hq; simp only [g, u]; rw [dite_eq_right hq, map_zero]
      · intro F hF
        rw [← facetSum_eq g (hE F hF).2]
        have : ∑ q ∈ univ.filter (fun q : Finset V => ⊥ ∉ q), boundary (cell F) q • g q =
            K.mkQ (M (Pi.single ⟨F, hF⟩ 1)) := by
          have e1 : M (Pi.single ⟨F, hF⟩ 1) =
              ∑ q ∈ univ.filter (fun q : Finset V => ⊥ ∉ q), boundary (cell F) q • u q := by
            ext q
            rw [hM, sum_eq_single ⟨F, hF⟩, Pi.single_eq_same, one_mul, Finset.sum_apply,
              sum_eq_single q.1]
            · simp only [u]
              rw [dite_eq_left q.2, Pi.smul_apply, Pi.single_eq_same]; simp
            · intro q' _ hne
              simp only [u]
              split_ifs with h
              · rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
                intro h'; exact hne (congrArg Subtype.val h').symm
              · simp
            · intro h
              exact absurd (show q.1 ∈ univ.filter (fun q : Finset V => ⊥ ∉ q) from
                mem_filter.mpr ⟨mem_univ q.1, (hR q.1 q.2).1⟩) h
            · intro F' _ hne; rw [Pi.single_eq_of_ne hne, zero_mul]
            · intro h; exact absurd (mem_univ _) h
          rw [e1, map_sum]
          exact sum_congr rfl fun q _ => (map_zsmul K.mkQ _ _).symm
        rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _
    have hz := hsol _ g hg
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ q : R, x q • u q.1 := by
      ext q
      rw [Finset.sum_apply, sum_eq_single q]
      · simp only [u]; rw [dite_eq_left q.2, Pi.smul_apply, Pi.single_eq_same]; simp
      · intro q' _ hne
        simp only [u]
        rw [dite_eq_left q'.2, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
      · intro h; exact absurd (mem_univ _) h
    rw [hx]
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
    exact (Submodule.Quotient.mk_eq_zero _).mp (hz q.1 (hR q.1 q.2).1 (hR q.1 q.2).2)
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℚ)]
    have h1 := LinearMap.finrank_range_add_finrank_ker M
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h1
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Set.toFinset_card] at hcard
    omega
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : Homology T (d + 1), x = 0 := by
    intro x
    obtain ⟨⟨f, hf, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hfE : ∀ F ∈ E, f F = 0 := by
      have : M (fun F => (f F.1 : ℚ)) = 0 := by
        ext q
        rw [hM, Pi.zero_apply]
        have h0 := congrFun hb q.1
        rw [eq_sum_cell f, map_sum, Finset.sum_apply] at h0
        have h1 : ∑ F, boundary (f F • cell F) q.1 = ∑ F : E, f F.1 * boundary (cell F.1) q.1 := by
          symm
          rw [← sum_subset (subset_univ E.toFinset)]
          · rw [← sum_coe_sort E.toFinset]
            refine sum_equiv (Equiv.subtypeEquivRight (by simp)) (by simp) fun F _ => ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
          · intro F _ hF
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
            by_cases h0 : f F = 0
            · rw [h0, zero_mul]
            obtain ⟨hT, hc⟩ := hf F h0
            rcases hT with h | ⟨q', a1, a2, a3, rfl⟩ | h
            · omega
            · rw [boundary_cell_apply, sum_eq_zero, mul_zero]
              intro v _
              rw [ite_eq_right]
              intro h
              have hv : v = ⊥ := by
                by_contra hv
                exact (hR q.1 q.2).1 (h ▸ mem_erase.mpr ⟨Ne.symm hv, mem_insert_self _ _⟩)
              subst hv
              rw [erase_insert a1] at h
              exact a3 (h ▸ q.2)
            · exact absurd (Set.mem_toFinset.mpr h) hF
        rw [h1] at h0
        exact_mod_cast h0
      have h2 := hinj (this.trans (map_zero M).symm)
      intro F hF
      have h3 : (f F : ℚ) = 0 := congrFun h2 ⟨F, hF⟩
      exact_mod_cast h3
    have hf0 : f = 0 := by
      rw [cycle_eq hb]
      refine sum_eq_zero fun q hq => ?_
      have hq' : ⊥ ∉ q := (mem_filter.mp hq).2
      have : f q = 0 := by
        by_contra h0
        obtain ⟨hT, hc⟩ := hf q h0
        rcases hT with h | ⟨q', -, -, -, rfl⟩ | h
        · omega
        · exact hq' (mem_insert_self _ _)
        · exact h0 (hfE q h)
      rw [this, zero_smul]
    subst hf0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)
  rw [key x, key y]

end Root

end HomotopyTypes
