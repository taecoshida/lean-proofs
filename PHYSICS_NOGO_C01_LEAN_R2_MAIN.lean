module
/-
PHYSICS-NOGO-C01-LEAN-001 R2 — main theorem.

`T1Statement` is the statement fixed in R1 (file `PHYSICS_NOGO_C01_LEAN_R1_STATEMENT.lean`,
unchanged).  `T1_full` proves it without additional hypotheses.
-/
public import PHYSICS_NOGO_C01_LEAN_R2_COSETTREE
@[expose] public section


open Matrix
open scoped LinearAlgebra.Projectivization

namespace KSProbe

/-- `Γ = SO₃(ℤ[1/6])` has a Kochen–Specker coloring. -/
theorem isKS_Gam : ∃ f, IsKS Gam f := isKS_Gam_of_arithmeticTree arithmeticTree_coset

/-- **Theorem T1.**  `S₃(6)` is Kochen–Specker colorable. -/
theorem T1_full : T1Statement := T1Statement_of_arithmeticTree arithmeticTree_coset

/-- The same theorem with `T1Statement` written out. -/
theorem T1_full_explicit :
    ∃ c : {p : ℙ ℚ (Fin 3 → ℚ) // ∃ (v : Fin 3 → ℤ) (hv : (fun i => (v i : ℚ)) ≠ 0),
        (∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d) ∧
        p = Projectivization.mk ℚ (fun i => (v i : ℚ)) hv ∧
        ∃ a b : ℕ, dotProduct v v = 2 ^ a * 3 ^ b} → Fin 2,
      ∀ u v w, Projectivization.orthogonal u.1 v.1 → Projectivization.orthogonal u.1 w.1 →
        Projectivization.orthogonal v.1 w.1 → (c u : ℕ) + (c v : ℕ) + (c w : ℕ) = 1 :=
  T1_full

/-- An elementary reading of T1, without projective space: there is a `{0,1}`-valued function on
integer vectors, even under `v ↦ -v`, whose values have sum `1` on any three pairwise orthogonal
primitive integer vectors with norms of the form `2^a 3^b`. -/
theorem T1_elementary :
    ∃ c : (Fin 3 → ℤ) → ℕ, (∀ v, c v = 0 ∨ c v = 1) ∧ (∀ v, c (-v) = c v) ∧
      ∀ u v w : Fin 3 → ℤ,
        (Primitive u ∧ ∃ a b : ℕ, u ⬝ᵥ u = 2 ^ a * 3 ^ b) →
        (Primitive v ∧ ∃ a b : ℕ, v ⬝ᵥ v = 2 ^ a * 3 ^ b) →
        (Primitive w ∧ ∃ a b : ℕ, w ⬝ᵥ w = 2 ^ a * 3 ^ b) →
        u ⬝ᵥ v = 0 → u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 → c u + c v + c w = 1 := by
  classical
  obtain ⟨c, hc⟩ := T1_full
  let q : (Fin 3 → ℤ) → Fin 3 → ℚ := fun v i => (v i : ℚ)
  let c' : (Fin 3 → ℤ) → ℕ := fun v =>
    if h : ∃ hv : q v ≠ 0, Projectivization.mk ℚ (q v) hv ∈ S36 then
      (c ⟨Projectivization.mk ℚ (q v) h.choose, h.choose_spec⟩ : ℕ) else 0
  have hval : ∀ v (hv : q v ≠ 0) (h : Projectivization.mk ℚ (q v) hv ∈ S36),
      c' v = (c ⟨Projectivization.mk ℚ (q v) hv, h⟩ : ℕ) := fun v hv h => by
    simp only [c']
    rw [dif_pos ⟨hv, h⟩]
  have hneg : ∀ v, q (-v) = -q v := fun v => by ext i; simp [q]
  have hmk : ∀ v (hv : q v ≠ 0) (hv' : q (-v) ≠ 0),
      Projectivization.mk ℚ (q (-v)) hv' = Projectivization.mk ℚ (q v) hv := fun v hv hv' =>
    (Projectivization.mk_eq_mk_iff' ℚ _ _ hv' hv).2 ⟨-1, by rw [hneg]; simp⟩
  refine ⟨c', fun v => ?_, fun v => ?_, ?_⟩
  · simp only [c']
    split_ifs with h
    · have := (c ⟨Projectivization.mk ℚ (q v) h.choose, h.choose_spec⟩).2
      omega
    · exact Or.inl rfl
  · by_cases h : ∃ hv : q v ≠ 0, Projectivization.mk ℚ (q v) hv ∈ S36
    · obtain ⟨hv, h⟩ := h
      have hv' : q (-v) ≠ 0 := by rw [hneg]; exact neg_ne_zero.2 hv
      have h' : Projectivization.mk ℚ (q (-v)) hv' ∈ S36 := by rw [hmk v hv hv']; exact h
      rw [hval v hv h, hval (-v) hv' h']
      congr 2
      exact Subtype.ext (hmk v hv hv')
    · have h' : ¬ ∃ hv : q (-v) ≠ 0, Projectivization.mk ℚ (q (-v)) hv ∈ S36 := by
        rintro ⟨hv', h'⟩
        have hv : q v ≠ 0 := fun h0 => hv' (by rw [hneg, h0, neg_zero])
        exact h ⟨hv, by rw [← hmk v hv hv']; exact h'⟩
      simp only [c']
      rw [dif_neg h, dif_neg h']
  · intro u v w hu hv hw huv huw hvw
    have ne : ∀ t : Fin 3 → ℤ, Primitive t → q t ≠ 0 := by
      intro t ht h0
      have hz : ∀ i, t i = 0 := fun i => by
        have := congrFun h0 i
        simpa [q] using this
      have := ht 0 fun i => by rw [hz i]
      simp at this
    have mem : ∀ t (ht : Primitive t ∧ ∃ a b : ℕ, t ⬝ᵥ t = 2 ^ a * 3 ^ b),
        Projectivization.mk ℚ (q t) (ne t ht.1) ∈ S36 := fun t ht =>
      ⟨t, ne t ht.1, ht.1, rfl, ht.2⟩
    have orth : ∀ (s t : Fin 3 → ℤ) (hs : Primitive s) (ht : Primitive t), s ⬝ᵥ t = 0 →
        Projectivization.orthogonal (Projectivization.mk ℚ (q s) (ne s hs))
          (Projectivization.mk ℚ (q t) (ne t ht)) := fun s t hs ht h => by
      rw [Projectivization.orthogonal_mk]
      have := congrArg (Int.cast : ℤ → ℚ) h
      simpa [dotProduct, q] using this
    rw [hval u _ (mem u hu), hval v _ (mem v hv), hval w _ (mem w hw)]
    exact hc _ _ _ (orth u v hu.1 hv.1 huv) (orth u w hu.1 hw.1 huw) (orth v w hv.1 hw.1 hvw)

end KSProbe

#print axioms KSProbe.height_claim
#print axioms KSProbe.cosetGraph_isTree
#print axioms KSProbe.arithmeticTree_coset
#print axioms KSProbe.T1_full
#print axioms KSProbe.T1_full_explicit
#print axioms KSProbe.T1_elementary
#print axioms KSProbe.exists_intAt
#print axioms KSProbe.old_neighbors_iff
#print axioms KSProbe.neighbors_distinct
#print axioms KSProbe.edgeGroup_root
