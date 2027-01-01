module
public import Marking
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
variable {P U W X H : Type} [Fintype P] [DecidableEq P] [Fintype U] [Fintype W]
  [AddCommGroup X] [AddCommGroup H] {d n : ℕ}
variable {D : Board n d P} {C : Matrix W U ℤ}
namespace Plays
variable (A : Plays D C) (e : Module.Basis U ℤ X) (v : W → X)
    (hv : ∀ w, v w = ∑ u, C w u • e u)

variable [NeZero n]
include hv in
omit [Fintype W] in
theorem presentation (S : Set W) :
    Presented (A.rows S) A.cols (A.tag e v S) := by
  have hz := A.off e v hv S
  have sub : A.rows S ⊆ Set.range D.r := fun _ h => h.1
  refine ⟨⟨hz,?_⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [D.reduce _ (fun q h => hz q (mt (@sub _) h))]
    have he : A.tag e v S ∘ D.r = (subgroup v S).mkQ ∘ A.wire e := funext (A.val e v S)
    rw [he]
    change (∑ i, D.M p i • (subgroup v S).mkQ (A.wire e i)) = 0
    simp only [← map_smul,← map_sum]
    change (subgroup v S).mkQ (act D.M (act D.B _) p) = 0
    rw [undo D.right,away _ _ p hp,map_zero]
  · intro H _ g hg
    have h (p) (hp : p ∉ Set.range A.input) : act D.M (g ∘ D.r) p = 0 := by
      rw [← D.reduce g (fun q h => hg.1 q (mt (@sub _) h))]
      exact hg.2 _ ⟨p,hp,rfl⟩
    obtain ⟨L,hL⟩ := A.lift_values e _ h
    have hker : subgroup v S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      have hh := hL (A.output w)
      have hn : D.r (A.output w) ∉ A.rows S := fun h => (A.live _ _).mp h ⟨w,hw,rfl⟩
      rw [A.sample e v hv,map_smul,Function.comp_apply,hg.1 _ hn] at hh
      simpa only [smul_smul,A.bb,one_smul,smul_zero] using congrArg (A.b w • ·) hh
    refine ⟨(subgroup v S).liftQ L hker,?_⟩
    rintro _ ⟨⟨p,rfl⟩,_⟩
    rw [A.val]
    exact hL p
  · intro H _ f g he
    have hh : f.comp (subgroup v S).mkQ = g.comp (subgroup v S).mkQ := by
      apply A.uniq e
      intro i
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← A.val]
      by_cases h : D.r i ∈ A.rows S
      · exact he _ h
      rw [hz _ h,map_zero,map_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (subgroup v S).mkQ_surjective x
    exact LinearMap.congr_fun hh y

def box (S : Set W) := complexOf d (A.rows S) A.cols
def tip (w : W) := insert ⊥ (D.r (A.output w))

omit [Fintype U] [Fintype W] in
theorem extra : IsExtra d A.cols := by
  rintro _ ⟨i,_,rfl⟩
  exact D.other i
omit [Fintype U] [Fintype W] in
theorem shape (S : Set W) : ∀ q ∈ A.rows S, ⊥ ∉ q ∧ q.card = d := by
  rintro _ ⟨⟨i,rfl⟩,_⟩
  exact D.main i

omit [Fintype U] [Fintype W] in
theorem fill (S : Set W) :
    A.box S = A.box ∅ ∪ A.tip '' S := by
  ext F
  constructor
  · rintro (h|⟨q,hq,hc,hn,rfl⟩|h)
    · exact Or.inl (Or.inl h)
    · by_cases he : q ∈ Set.range D.r
      · have hm : q ∈ (D.r ∘ A.output) '' S := by
          by_contra hh
          exact hn ⟨he,hh⟩
        obtain ⟨w,hw,rfl⟩ := hm
        exact Or.inr ⟨w,hw,rfl⟩
      exact Or.inl (Or.inr (Or.inl ⟨q,hq,hc,fun h => he h.1,rfl⟩))
    exact Or.inl (Or.inr (Or.inr h))
  rintro ((h|⟨q,hq,hc,hn,rfl⟩|h)|⟨w,hw,rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨q,hq,hc,fun hh => hn ⟨hh.1,by simp⟩,rfl⟩)
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl ⟨_,(D.main _).1,(D.main _).2,
    fun hh => hh.2 ⟨w,hw,rfl⟩,rfl⟩)

include hv in
omit [Fintype W] in
theorem model (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    Model d (Fintype.card U) v (A.box ∅) A.tip := by
  have hi := D.row_inj.comp A.output.injective
  refine ⟨hn,fun _ h => Or.inl h,complexOf_isComplex A.extra,
    fun _ h => card_le A.extra h,
    fun i j hh => hi (Blocks.Setup.cone_inj (D.main _).1 (D.main _).1 hh),?_,?_,?_⟩
  · intro i
    have ht : (A.tip i).card = d+1 := by
      rw [tip,card_insert_of_notMem (D.main _).1,(D.main _).2]
    refine ⟨?_,ht⟩
    rintro (h|⟨q,hq,_,hn',eq⟩|h)
    · omega
    · apply hn'
      rw [← Blocks.Setup.cone_inj (D.main _).1 hq eq]
      exact ⟨⟨_,rfl⟩,by simp⟩
    exact (A.extra _ h).2 (mem_insert_self _ _)
  · intro S
    rw [← A.fill]
    exact computed A.extra (A.shape S) _ (A.presentation e v hv S)
  intro S hS hf
  rw [← A.fill]
  apply is_tree A.extra (A.shape S) _ (A.presentation e v hv S) hd (by simpa using hn)
  have h := Set.ncard_add_ncard_compl (Set.range A.input)
  rw [Set.ncard_range_of_injective A.input.injective,Nat.card_eq_fintype_card (α:=U)] at h
  have hsub : (D.r ∘ A.output) '' S ⊆ Set.range D.r := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,rfl⟩
  have h' := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [Set.ncard_image_of_injective _ hi,hS,Set.ncard_range_of_injective D.row_inj] at h'
  rw [cols,Set.ncard_image_of_injective _ D.col_inj,rows]
  omega
end Plays
end Film
end
#print axioms Film.Plays.model
