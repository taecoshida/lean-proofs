module
public import Escape
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def linked (S : World d) := ∀ ⦃y⦄, y ∈ S → S ⊆ reach S {y}

theorem transfer (hl : linked S) (h : y ∈ reach A S) (hy : y ∈ reach B F) (hb : y ∈ B)
    (hab : A ⊆ B) (hs : S ⊆ B) : reach A S ⊆ reach B F := by
  obtain ⟨z,hz,hz'⟩ := backwards h hy hb hab
  exact compare (Subset.trans (hl hz) (compare (singleton_subset_iff.mpr hz')
    fun _ _ => @hs _)) fun _ _ => @hab _

def island (W : World d) (x : Site d) (r : ℕ) :=
  let R := box x r \ W
  reach R {x} ∩ R

theorem dry (h : y ∈ island W x r) : y ∈ box x r ∧ y ∉ W :=
  mem_sdiff.mp (mem_inter.mp h).2

theorem local_island (hx : x ∉ W) : x ∈ island W x r :=
  mem_inter.mpr ⟨start (mem_singleton_self _),mem_sdiff.mpr ⟨box_mem.mpr (selfIn _ _),hx⟩⟩

theorem connected (W : World d) (x : Site d) (r : ℕ) : linked (island W x r) := by
  let R := box x r \ W
  let B := island W x r
  have hh : reach R {x} ⊆ reach B {x} :=
    compare start fun _ ha hb => mem_inter.mpr ⟨ha,hb⟩
  intro y hy
  have hy' : y ∈ B := hy
  obtain ⟨z,hz,hz'⟩ := backwards (hh (mem_inter.mp hy').1)
    (start (mem_singleton_self y) : y ∈ reach B {y}) hy' (Subset.refl _)
  obtain rfl := mem_singleton.mp hz
  exact Subset.trans (inter_subset_left.trans hh)
    (compare (singleton_subset_iff.mpr hz') fun _ _ => id)

theorem island_larger (h : inside x y t) (hle : r+t ≤ s) (hy : y ∉ W)
    (he : x = y ∨ x ∈ nbr y) : island W x r ⊆ island W y s := by
  let R := box y s \ W
  have ha : box x r \ W ⊆ R := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨box_mem.mpr (concat (box_mem.mp hi) h hle),hv⟩
  have hh : x ∈ reach R {y} := by
    have hy' : y ∈ reach R {y} := start (mem_singleton_self _)
    rcases he with he|he
    · exact he ▸ hy'
    exact push hy' (mem_sdiff.mpr ⟨box_mem.mpr (selfIn _ _),hy⟩) he
  exact inter_subset_inter (compare (singleton_subset_iff.mpr hh) (fun _ _ => @ha _)) ha

theorem all_island (h : Disjoint (box x r) W) : box x r ⊆ island W x r := by
  have ha : box x r ⊆ box x r \ W :=
    fun _ hi => mem_sdiff.mpr ⟨hi,disjoint_left.mp h hi⟩
  intro i hi
  exact mem_inter.mpr ⟨follow (start (mem_singleton_self x))
    (Seeds.connect_full (selfIn x r) (box_mem.mp hi) (fun _ hv => lit.mpr (ha (box_mem.mpr hv)))),ha hi⟩

theorem island_edge (hx : x ∉ W) (h : ¬Disjoint (box x r) W) :
    ∃ y ∈ island W x r, y ∈ nearSet W := by
  obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp h
  have hz' : z ∈ reach (box x r) {x} := follow (start (mem_singleton_self x))
    (Seeds.connect_full (selfIn x r) (box_mem.mp hz) (fun _ hv => lit.mpr (box_mem.mpr hv)))
  by_contra! hh
  have hc : reach (box x r) {x} ⊆ reach (box x r \ W) {x} := by
    apply least start
    intro i hi ha j he
    have hw' : i ∉ W := by
      cases reached.mp hi with
      | start hm => rwa [mem_singleton.mp hm]
      | move hm hb hv =>
        exact fun h => hh _ (mem_inter.mpr ⟨reached.mpr hm,hb⟩) (adjacent.mpr ⟨_,h,rev hv⟩)
    exact push hi (mem_sdiff.mpr ⟨ha,hw'⟩) he
  cases reached.mp (hc hz') with
  | start hm => exact hx ((mem_singleton.mp hm) ▸ hw)
  | move hm hb hv =>
    exact hh _ (mem_inter.mpr ⟨reached.mpr hm,hb⟩) (adjacent.mpr ⟨_,hw,rev hv⟩)


end
end Shore
#print axioms Shore.island_edge
