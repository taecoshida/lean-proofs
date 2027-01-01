module
public import RootCoker
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

variable (c : J → C m d)
def simplexOf (i : J) := (c i).val
def coords (i : J) (r : R m d) : ℤ := A _ d r (c i)
abbrev rel := Submodule.span ℤ (Set.range (coords c))
abbrev cok := (R m d → ℤ) ⧸ rel c
def shape : Set (Finset (Fin (m+1))) := {G | G.card ≤ d ∨ G ∈ Set.range (simplexOf c)}

theorem on_set (hd : 1 ≤ d) [Nonempty J] : onVertices d (shape c) := by
  have he (j : J) : (simplexOf c j).card = d+1 := col_iff.mp (c j).property
  have hs : ∀ F ∈ shape c, F.card ≤ d+1 := by
    rintro F (h|⟨i,rfl⟩)
    · omega
    exact (he i).le
  obtain ⟨i⟩ := ‹Nonempty J›
  refine ⟨?_,fun _ => Or.inl (by simpa using hd),hs,_,Or.inr ⟨i,rfl⟩,he i⟩
  intro G h H' hH
  rcases eq_or_ssubset_of_subset hH with rfl|hlt
  · exact h
  have := card_lt_card hlt
  have := hs G h
  exact Or.inl (by omega)

theorem relations : columns (shape c) d = Set.range (coords c) := by
  ext v
  constructor
  · rintro ⟨F,(h|⟨i,rfl⟩),hc,rfl⟩
    · omega
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨simplexOf c i,Or.inr ⟨i,rfl⟩,col_iff.mp (c i).property,rfl⟩

theorem quotient_eq : Nonempty (Homology (shape c) d ≃ₗ[ℤ] cok c) := by
  obtain ⟨e⟩ := full_eq (T:=shape c) (d:=d) (fun _ hh => Or.inl hh)
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ (by rw [relations]))⟩

theorem size_bound' {F} (h : F ∈ shape c) : F.card ≤ d+1 := by
  rcases h with h|⟨i,rfl⟩
  · omega
  exact (col_iff.mp (c i).property).le

variable [Fintype J]
theorem no_top (h : LinearIndependent ℤ (coords c)) (z : Finset (Fin (m+1)) → ℤ)
    (hz : z ∈ chains (shape c) (d+1)) (hb : boundary z = 0) : z = 0 := by
  have hi := h
  have hinj : Function.Injective (simplexOf c) := by
    intro i j he
    apply hi.injective
    funext G
    change boundary (cell (simplexOf c i)) G.val = boundary (cell (simplexOf c j)) G.val
    rw [he]
  have he : (∑ i, z (simplexOf c i) • cell (simplexOf c i)) = z := by
    rw [← sum_image (f:=fun F => z F • cell F) hinj.injOn]
    conv_rhs => rw [eq_sum_cell z]
    refine sum_subset (subset_univ _) (fun F _ hn => ?_)
    have h0 : z F = 0 := by
      by_contra hne
      obtain ⟨hh,hc⟩ := hz F hne
      rcases hh with hh|⟨i,rfl⟩
      · omega
      exact hn (mem_image_of_mem _ (mem_univ i))
    rw [h0,zero_smul]
  have hf := congrArg (proj d ∘ boundary) he
  simp only [Function.comp_apply,map_sum,map_smul,hb,map_zero] at hf
  have h0 := Fintype.linearIndependent_iff.mp hi (fun i => z (simplexOf c i)) hf
  conv_lhs => rw [← he]
  exact sum_eq_zero (fun i _ => by rw [h0,zero_smul])

theorem away (h : LinearIndependent ℤ (coords c)) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (Homology (shape c) k) := by
  have key : ∀ x : Homology (shape c) k, x = 0 := by
    intro x
    obtain ⟨⟨z,hz,hb⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rcases lt_or_gt_of_ne hk with hl|hr
    · rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap]
      change z ∈ _
      rw [cycle_eq hb]
      refine Submodule.sum_mem _ (fun q hq => ?_)
      by_cases h0 : z q = 0
      · rw [h0,zero_smul]; exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
      intro F hF
      have he : F = insert ⊥ q := by by_contra hn; exact hF (by simp [cell,hn])
      have hc : F.card = k+1 := by
        rw [he,card_insert_of_notMem (mem_filter.mp hq).2,(hz q h0).2]
      exact ⟨Or.inl (by omega),hc⟩
    · have he : z = 0 := by
        by_cases e : k = d+1
        · subst k; exact no_top c h z hz hb
        funext G
        by_contra hn
        obtain ⟨hh,hc⟩ := hz G hn
        have := size_bound' c hh
        omega
      rw [show (⟨z,hz,hb⟩ : cycles (shape c) k) = 0 from Subtype.ext he,
        Submodule.Quotient.mk_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩


theorem rational (h : LinearIndependent ℤ (coords c)) (hf : Finite (cok c)) :
    RationalAcyclic (shape c) := by
  apply rational_acyclic
  intro k
  by_cases e : k = d
  · subst k
    obtain ⟨e⟩ := quotient_eq c
    exact Finite.of_injective e e.injective
  have := away c h e
  infer_instance

#print axioms quotient_eq
#print axioms rational
end
end PowerPack
