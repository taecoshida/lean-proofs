module
public import Solution
@[expose] public section

/-! For a complex with full skeleton the presentation matrix is square
when rational solutions vanish and there are at most as many relations as
generators. The surjectivity argument follows HomotopyTypes/Homology.lean. -/
open Finset
namespace HomotopyTypes
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]
  {d : ℕ} {R E : Set (Finset V)}
theorem full_rank_lower (hE : IsExtra d E) (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d)
    (hsol : ∀ (H : Type) [AddCommGroup H] [Module ℚ H] (g : Finset V → H),
      Satisfies R E g → ∀ q, ⊥ ∉ q → q.card = d → g q = 0) :
    R.ncard ≤ E.ncard := by
  classical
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
  have h1 := LinearMap.finrank_range_add_finrank_ker M
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h1
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Set.toFinset_card]
  omega

def topFaces (d : ℕ) (T : Set (Finset V)) := {F ∈ T | F.card = d + 1}

omit [Fintype V] in
theorem topFaces_eq (hE : IsExtra d E) :
    topFaces d (complexOf d R E) =
      (insert (⊥ : V)) '' ({q : Finset V | ⊥ ∉ q ∧ q.card = d} \ R) ∪ E := by
  ext F
  constructor
  · rintro ⟨h,hc⟩
    rcases h with h|⟨q,h1,h2,h3,rfl⟩|h
    · omega
    · exact Or.inl ⟨q,⟨⟨h1,h2⟩,h3⟩,rfl⟩
    · exact Or.inr h
  · rintro (⟨q,⟨⟨h1,h2⟩,h3⟩,rfl⟩|h)
    · exact ⟨Or.inr (Or.inl ⟨q,h1,h2,h3,rfl⟩), by rw [card_insert_of_notMem h1,h2]⟩
    · exact ⟨Or.inr (Or.inr h), (hE _ h).1⟩

theorem count_topFaces (hE : IsExtra d E)
    (hR : ∀ q ∈ R, ⊥ ∉ q ∧ q.card = d) (heq : E.ncard = R.ncard) :
    (topFaces d (complexOf d R E)).ncard = (Fintype.card V - 1).choose d := by
  classical
  let Q := {q : Finset V | ⊥ ∉ q ∧ q.card = d}
  have e : Q = ↑((univ.erase (⊥ : V)).powersetCard d) := by
    ext q
    simp only [Q, Set.mem_ofPred_eq, Finset.mem_coe, mem_powersetCard]
    constructor
    · exact fun ⟨h,hc⟩ => ⟨fun i hi => mem_erase.mpr ⟨by rintro rfl; exact h hi,mem_univ _⟩,hc⟩
    · exact fun ⟨h,hc⟩ => ⟨fun hm => (mem_erase.mp (h hm)).1 rfl,hc⟩
  have hc : Q.ncard = (Fintype.card V - 1).choose d := by
    rw [e,Set.ncard_coe_finset,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
  have hi : Set.InjOn (insert (⊥ : V)) (Q \ R) := by
    intro x hx y hy h
    simpa only [erase_insert hx.1.1,erase_insert hy.1.1] using
      congrArg (fun F : Finset V => F.erase ⊥) h
  have hd : Disjoint ((insert (⊥ : V)) '' (Q \ R)) E := by
    rw [Set.disjoint_left]
    rintro _ ⟨q,_,rfl⟩ hf
    exact (hE _ hf).2 (mem_insert_self _ _)
  rw [topFaces_eq hE,Set.ncard_union_eq hd,hi.ncard_image,heq,← hc]
  exact Set.ncard_sdiff_add_ncard_of_subset (show R ⊆ Q from fun q => hR q)
end HomotopyTypes
