module
public import Senders
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def used (U B A : World d) := reach (A ∩ U) B ∩ U
def flags (T W U D A H Z : World d) :=
  (A ∩ U) ∪ ((nearSet (H ∩ U) ∪ (Z \ D)) ∩ (T \ W))
def front (T W U D A H Z : World d) :=
  reach (flags T W U D A H Z) (rest T W U)
def tally (W R : World d) := #((R \ W) ∩ nearSet W)
def count (T W U : World d) := #(rest T W U ∩ nearSet W)

theorem tally_le {R : World d} (h : R ⊆ S) : tally W R ≤ tally W S :=
  card_le_card (inter_subset_inter (sdiff_subset_sdiff h (Subset.refl _)) (Subset.refl _))
theorem tally_base (T W U D A H Z : World d) :
    count T W U ≤ tally W (front T W U D A H Z) := by
  exact card_le_card (inter_subset_inter (fun _ h =>
    mem_sdiff.mpr ⟨start h,(resting.mp h).2.1⟩) (Subset.refl _))

theorem plus_one (hu : U ⊆ T \ W) (hl : left W U B A) :
    count T W U + 1 ≤ count T W (U \ used U B A) := by
  obtain ⟨i,hi,h,hj⟩ := hl
  have he : i ∉ rest T W U ∩ nearSet W := fun he => (resting.mp (mem_inter.mp he).1).2.2 h
  unfold count
  rw [← card_insert_of_notMem he]
  apply card_le_card
  intro j hm
  rcases mem_insert.mp hm with rfl|hm
  · exact mem_inter.mpr ⟨resting.mpr ⟨(mem_sdiff.mp (hu h)).1,(mem_sdiff.mp (hu h)).2,
      fun hn => (mem_sdiff.mp hn).2 (mem_inter.mpr ⟨hi,h⟩)⟩,hj⟩
  simp only [mem_inter,resting,mem_sdiff] at *
  tauto

theorem predictable (h : ∀ i ∈ used U B A, i ∈ A ↔ i ∈ F) :
    reach (F ∩ U) B = reach (A ∩ U) B := by
  apply freeze_reach
  intro i hi
  by_cases hu : i ∈ U
  · simp [hu,h i (mem_inter.mpr ⟨hi,hu⟩)]
  simp [hu]

theorem occupation (hl : linked B) (hb : B ⊆ T \ W)
    (hd : Disjoint B D) (hz : B ⊆ Z) (hg : ready W (rest T W U) U B A H) :
    reach (A ∩ U) B ⊆ front T W U D A H Z := by
  let K := rest T W U
  let J := flags T W U D A H Z
  have hj : A ∩ U ⊆ J := subset_union_left
  have hi : B ⊆ J := fun i h => mem_union_right _ (mem_inter.mpr
    ⟨mem_union_right _ (mem_sdiff.mpr ⟨hz h,disjoint_left.mp hd h⟩),hb h⟩)
  rcases hg.2 with h|h
  · obtain ⟨i,hb',hk⟩ := not_disjoint_iff.mp h
    exact transfer hl (start hb') (start hk) (hi hb') hj hi
  obtain ⟨i,hh,hs⟩ := not_disjoint_iff.mp h
  obtain ⟨ha,hk⟩ := mem_inter.mp hs
  obtain ⟨hr,ho⟩ := mem_inter.mp ha
  obtain ⟨j,hj',he⟩ := adjacent.mp hk
  have h' := resting.mp hj'
  have hjj : j ∈ J := mem_union_right _ (mem_inter.mpr ⟨mem_union_left _
    (adjacent.mpr ⟨i,mem_inter.mpr ⟨hh,(mem_inter.mp ho).2⟩,rev he⟩),mem_sdiff.mpr ⟨h'.1,h'.2.1⟩⟩)
  exact transfer hl (push hr ho (rev he)) (start hj') hjj hj hi

theorem progress (hl : linked B) (hb : B ⊆ T \ W)
    (hd : Disjoint B D) (hz : B ⊆ Z) (hg : ready W (rest T W U) U B A H)
    (a h f : World d) :
    front T W (U \ used U B A) (D ∪ B) a h f ⊆
    front T W U D (patch (used U B A) A a) (patch (used U B A) H h) (patch B Z f) := by
  let R := used U B A
  have eq : reach (patch R A a ∩ U) B = reach (A ∩ U) B :=
    predictable fun _ hi => (patch_on hi).symm
  have hg' : ready W (rest T W U) U B (patch R A a) (patch R H h) := by
    constructor
    · unfold left;rw [eq];exact hg.1
    rcases hg.2 with e|e
    · exact Or.inl e
    obtain ⟨i,hh,hs⟩ := not_disjoint_iff.mp e
    obtain ⟨hi,hk⟩ := mem_inter.mp hs
    obtain ⟨hr,ha⟩ := mem_inter.mp hi
    have hi' : i ∈ R := mem_inter.mpr ⟨hr,(mem_inter.mp ha).2⟩
    right
    apply not_disjoint_iff.mpr
    refine ⟨i,(patch_on hi').mpr hh,?_⟩
    unfold send
    rw [eq]
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hr,mem_inter.mpr
      ⟨(patch_on hi').mpr (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩⟩,hk⟩
  have hh := occupation hl hb hd (Z:=patch B Z f) (fun _ hi => (patch_on hi).mpr (hz hi)) hg'
  rw [eq] at hh
  apply compare
  · intro i hi
    obtain ⟨ht,hw,hu⟩ := resting.mp hi
    by_cases e : i ∈ U
    · exact hh (mem_inter.mp (Classical.byContradiction fun hg => hu (mem_sdiff.mpr ⟨e,hg⟩) : i ∈ R)).1
    exact start (resting.mpr ⟨ht,hw,e⟩)
  intro i _ hi
  simp only [flags,mem_union,mem_sdiff,mem_inter,patch_mem,adjacent] at hi ⊢
  rcases hi with ⟨ha,hu,he⟩|⟨h1,h2⟩
  · exact Or.inl ⟨Or.inr ⟨ha,he⟩,hu⟩
  refine Or.inr ⟨?_,h2⟩
  rcases h1 with ⟨j,⟨hj,hu,he⟩,hm⟩|hf
  · exact Or.inl ⟨j,⟨Or.inr ⟨hj,he⟩,hu⟩,hm⟩
  tauto

theorem idle (Z f : World d) :
    front T W U (D ∪ B) A H f ⊆ front T W U D A H (patch B Z f) := by
  apply grow _ (Subset.refl _)
  intro i hi
  simp only [flags,mem_union,mem_sdiff,mem_inter,patch_mem] at hi ⊢
  tauto

end
end Shore
#print axioms Shore.progress
