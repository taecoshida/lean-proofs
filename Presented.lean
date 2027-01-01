module
public import Family
@[expose] public section

/-! Universal coefficients for the full-skeleton presentation.
Adapted from HomotopyTypes.homology_iso. The target is arbitrary,
so it can include a free summand in the common intersection. -/
open Finset HomotopyTypes
namespace Triangular
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]
  {d : ℕ} {R E : Set (Finset V)} {A : Type} [AddCommGroup A]

structure Presented (R E : Set (Finset V)) (φ : Finset V → A) : Prop where
  ok : Satisfies R E φ
  lift : ∀ (H : Type) [AddCommGroup H] (g : Finset V → H), Satisfies R E g →
    ∃ f : A →ₗ[ℤ] H, ∀ p ∈ R, f (φ p) = g p
  unique : ∀ (H : Type) [AddCommGroup H] (f g : A →ₗ[ℤ] H),
    (∀ p ∈ R, f (φ p) = g (φ p)) → f = g

theorem computed (hE : IsExtra d E) (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d)
    (φ : Finset V → A) (h : Presented R E φ) :
    Nonempty (Homology (complexOf d R E) d ≃+ A) := by
  have hφ := h.ok
  let T := complexOf d R E
  let Q := univ.filter (fun q : Finset V => ⊥ ∉ q)
  -- the map on chains
  let Φ : (Finset V → ℤ) →ₗ[ℤ] A :=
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
  obtain ⟨L,hL⟩ := h.lift _ g hg
  have hB : B ≤ LinearMap.ker (Φ.comp (cycles T d).subtype) := by
    rintro x ⟨f, hf, hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hx]
    exact hΦb f hf
  let Ψ : Homology T d →ₗ[ℤ] A := B.liftQ (Φ.comp (cycles T d).subtype) hB
  have hΨ : ∀ q, ⊥ ∉ q → q.card = d → Ψ (g q) = φ q := by
    intro q h1 h2
    simp only [Ψ, g, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, e]
    rw [dite_eq_left ⟨h1, h2⟩]
    exact hcone q h1
  have hleft : Function.LeftInverse L Ψ := by
    intro x
    obtain ⟨y,rfl⟩ := B.mkQ_surjective x
    rw [hmk,map_sum,map_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [map_smul,map_smul]
    by_cases hr : q ∈ R
    · rw [hΨ _ (hR _ hr).1 (hR _ hr).2,hL _ hr]
    · rw [hg.1 _ hr,map_zero,map_zero]
  have hright : Ψ.comp L = LinearMap.id := by
    apply h.unique
    intro p hp
    rw [LinearMap.comp_apply,hL _ hp,hΨ p (hR p hp).1 (hR p hp).2,LinearMap.id_apply]
  exact ⟨(LinearEquiv.ofBijective Ψ ⟨hleft.injective,fun a =>
    ⟨L a,LinearMap.congr_fun hright a⟩⟩).toAddEquiv⟩

theorem is_tree (hE : IsExtra d E) (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d)
    (φ : Finset V → A) (h : Presented R E φ) [Finite A] (hd : 1 ≤ d)
    (hn : d+1 ≤ Fintype.card V) (hc : E.ncard ≤ R.ncard) :
    RealizesTree d (complexOf d R E) A := by
  have hs : ∀ (H : Type) [AddCommGroup H] [Module ℚ H] (g : Finset V → H),
      Satisfies R E g → ∀ q, ⊥ ∉ q → q.card = d → g q = 0 := by
    intro H _ _ g hg q _ _
    by_cases hr : q ∈ R
    · obtain ⟨L,hL⟩ := h.lift _ g hg
      rw [← hL q hr]
      have hz := congrArg L (addOrderOf_nsmul_eq_zero (φ q))
      rw [map_nsmul,map_zero] at hz
      rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
      exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (addOrderOf_pos (φ q)).ne')
    exact hg.1 _ hr
  have cnt := count_topFaces hE hR (le_antisymm hc (full_rank_lower hE hR hs))
  obtain ⟨u⟩ := computed hE hR φ h
  have ho : ∀ j, j ≠ d → Subsingleton (Homology (complexOf d R E) j) := by
    intro j hj
    rcases Nat.lt_trichotomy j (d+1) with h'|rfl|h'
    · exact homology_low (by omega)
    · exact homology_top hE hR hc hs
    · exact homology_high hE h'
  refine ⟨complexOf_isComplex hE,fun v => Or.inl (by simpa using hd),fun _ h' => Or.inl h',
    fun _ h' => card_le hE h',?_,cnt,?_,⟨u⟩,ho⟩
  · exact (Set.ncard_pos (Set.toFinite _)).mp (by rw [cnt]; exact Nat.choose_pos (by omega))
  · apply rational_acyclic
    intro j
    by_cases he : j = d
    · subst j; exact Finite.of_equiv _ u.symm.toEquiv
    have := ho j he
    infer_instance
end Triangular
#print axioms Triangular.computed
#print axioms Triangular.is_tree
