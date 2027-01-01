module

public import Transport
public import HomotopyTypes.Homology

@[expose] public section

/-! Interface to the signed boundary used by the realization theorem.
The cone below works for an arbitrary vertex in the original linear order. -/
namespace VChain
noncomputable section
open HomotopyTypes VChain.Frame Finset
variable {V : Type} [LinearOrder V] [Fintype V]

theorem cell_basis (F : Finset V) : Pi.basisFun ℤ (Finset V) F = cell F :=
  Pi.basisFun_apply _ _ _

theorem face_span (F : Finset V) : boundary (cell F) ∈ Submodule.span ℤ
    (Pi.basisFun ℤ (Finset V) '' {G : Finset V | G ⊆ F ∧ G.card + 1 = F.card}) := by
  have e : boundary (cell F) = ∑ v ∈ F, incidence v (F.erase v) • cell (F.erase v) := by
    ext G
    rw [boundary_cell_apply,Finset.sum_apply]
    apply sum_congr rfl
    intro v _
    by_cases h : F.erase v = G
    · subst G
      simp [cell]
    · simp [cell,h,Ne.symm h]
  rw [e]
  apply Submodule.sum_mem
  intro v hv
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨F.erase v,⟨erase_subset _ _,card_erase_add_one hv⟩,cell_basis _⟩

abbrev simplex (V : Type) [LinearOrder V] [Fintype V] : Frame where
  I := Finset V
  E := Finset V → ℤ
  b := Pi.basisFun ℤ _
  d := boundary
  r := card
  sub := (· ⊆ ·)
  base := ∅
  base0 := rfl
  uniq _ := card_eq_zero.mp
  dd := boundary_boundary
  faces F := by rw [cell_basis]; exact face_span F

@[simp] theorem simplex_b (F : Finset V) : (simplex V).b F = cell F := cell_basis _

theorem simplex_ch (K : Set (Finset V)) (k : ℕ) :
    (simplex V).ch K k = chains K k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨F,⟨hF,e⟩,rfl⟩
    rw [simplex_b]
    intro G hg
    by_cases h : G = F
    · subst G
      exact ⟨hF,e⟩
    · exact (hg (by simp [cell,h])).elim
  · intro z hz
    rw [eq_sum_cell z]
    apply Submodule.sum_mem
    intro F _
    by_cases h : z F = 0
    · rw [h,zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      rw [← simplex_b]
      exact gen (hz F h).1 (hz F h).2

theorem simplex_hom (K : Set (Finset V)) (k : ℕ) :
    (simplex V).Hom K k = HomotopyTypes.Homology K k := by
  unfold Frame.Hom Frame.D Frame.Z
  rw [simplex_ch,simplex_ch]
  rfl

def joinAt (v : V) (z : Finset V → ℤ) (F : Finset V) : ℤ :=
  if v ∈ F then incidence v (F.erase v) * z (F.erase v) else 0

omit [Fintype V] in
theorem sign_sq (v : V) (F : Finset V) : incidence v F * incidence v F = 1 := by
  unfold incidence
  rw [← mul_pow]
  norm_num

theorem join_boundary (v : V) (z : Finset V → ℤ) (hc : boundary z = 0) :
    boundary (joinAt v z) = z := by
  ext F
  rw [boundary_apply]
  by_cases hv : v ∈ F
  · let G := F.erase v
    have nv : v ∉ G := notMem_erase _ _
    have eq : insert v G = F := insert_erase hv
    have he : ∑ w ∈ Fᶜ, incidence w G * z (insert w G) = -(incidence v G * z F) := by
      have t := congrFun hc G
      have ec : Gᶜ = insert v Fᶜ := by
        ext x
        simp only [G,mem_compl,mem_erase,mem_insert]
        tauto
      rw [boundary_apply,ec,sum_insert (by simp [hv]),eq,Pi.zero_apply] at t
      exact eq_neg_of_add_eq_zero_right t
    have ev : ∑ w ∈ Fᶜ, incidence w F * joinAt v z (insert w F) =
        -incidence v G * ∑ w ∈ Fᶜ, incidence w G * z (insert w G) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      have ne : w ≠ v := by rintro rfl; exact mem_compl.mp hw hv
      have ew : (insert w F).erase v = insert w G := by
        ext x
        simp only [G,mem_erase,mem_insert]
        grind
      have ew' : w ∉ G := fun h => mem_compl.mp hw (erase_subset v F h)
      have es : incidence w F = (if v < w then -1 else 1) * incidence w G :=
        eq ▸ incidence_insert (w := w) nv
      rw [joinAt,ite_eq_left (mem_insert_of_mem hv),ew,incidence_insert ew',es]
      rcases lt_or_gt_of_ne ne with h|h
      · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
      · rw [ite_eq_right h.not_gt,ite_eq_left h]; ring
    rw [ev,he,neg_mul_neg,← mul_assoc,sign_sq,one_mul]
  · rw [sum_eq_single_of_mem v (mem_compl.mpr hv)]
    · rw [joinAt,ite_eq_left (mem_insert_self _ _),erase_insert hv,← mul_assoc,sign_sq,one_mul]
    · intro w _ hw
      simp [joinAt,hv,Ne.symm hw]

theorem simplex_fills {K : Set (Finset V)} (v : V) (hp : ∀ F ∈ K, insert v F ∈ K) :
    (simplex V).Fills K := by
  intro k z hz hc
  rw [simplex_ch] at hz
  refine ⟨joinAt v z,?_,join_boundary v z hc⟩
  rw [simplex_ch]
  intro F hF
  by_cases hv : v ∈ F
  · have h0 : z (F.erase v) ≠ 0 := fun h => hF (by simp [joinAt,h])
    obtain ⟨hm,hr⟩ := hz _ h0
    exact ⟨insert_erase hv ▸ hp _ hm, (card_erase_add_one hv).symm.trans (congrArg (·+1) hr)⟩
  · exact (hF (by simp [joinAt,hv])).elim

end
end VChain
#print axioms VChain.simplex_hom
#print axioms VChain.simplex_fills
