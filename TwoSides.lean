module
public import Island
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

def rest (T W U : World d) := (T \ W) \ U
@[simp] theorem resting : x ∈ rest T W U ↔ x ∈ T ∧ x ∉ W ∧ x ∉ U := by
  simp [rest,and_assoc]

def chamber (T W U : World d) (r : ℕ) :=
  W ⊆ T ∧ U ⊆ T \ W ∧ ∃ V : World d, W ⊆ V ∧ padded U (r+1) ⊆ V ∧
    padded V (r+2) ⊆ T

theorem padded_mono (h : S ⊆ V) : padded S r ⊆ padded V r := biUnion_subset_biUnion_of_subset_left _ h
theorem pad_self : S ⊆ padded S r := fun i hi => mem_biUnion.mpr ⟨i,hi,box_mem.mpr (selfIn _ _)⟩

theorem inner (h : chamber T W U r) : nearSet U ⊆ T := by
  obtain ⟨_,_,V,_,hU,hV⟩ := h
  intro i hi
  obtain ⟨j,hj,he⟩ := adjacent.mp hi
  exact hV (mem_biUnion.mpr ⟨j,hU (pad_self hj),box_mem.mpr
    (fun k => (near_step he k).trans (by omega))⟩)

theorem smaller (h : chamber T W U r) (he : B ⊆ U) : chamber T W B r := by
  obtain ⟨a,b,V,c,f,g⟩ := h
  exact ⟨a,he.trans b,V,c,(padded_mono he).trans f,g⟩

def left (W U B A : World d) := ∃ y ∈ reach (A ∩ U) B, y ∈ U ∧ y ∈ nearSet W
def right (K U B A : World d) := ∃ y ∈ reach (A ∩ U) B, y ∈ K ∧ y ∈ A

theorem left_mono (ha : A ⊆ F) (hb : B ⊆ C) (h : left W U B A) : left W U C F := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,grow (inter_subset_inter ha (Subset.refl _)) hb hy,he⟩

theorem right_mono (ha : A ⊆ F) (hb : B ⊆ C) (h : right K U B A) : right K U C F := by
  obtain ⟨y,hy,hk,he⟩ := h
  exact ⟨y,grow (inter_subset_inter ha (Subset.refl _)) hb hy,hk,ha he⟩

theorem trap (hc : chamber T W U r) (hb : B ⊆ T \ W)
    (hl : ¬left W U B (seen T η)) (hr : ¬right (rest T W U) U B (seen T η))
    (hx : x ∈ B) : ¬(cluster η x).Infinite := by
  let A := seen T η
  have hh (v) (hv : v ∈ reach (A ∩ U) B) (he : η v = true) : v ∈ A ∩ U := by
    have hd : v ∈ T \ W := by
      cases reached.mp hv with
      | start hm => exact hb hm
      | move hm ho hg =>
        have hu := (mem_inter.mp ho).2
        exact mem_sdiff.mpr ⟨inner hc (adjacent.mpr ⟨_,hu,hg⟩),
          fun h => hl ⟨_,reached.mpr hm,hu,adjacent.mpr ⟨_,h,rev hg⟩⟩⟩
    obtain ⟨ht,hw⟩ := mem_sdiff.mp hd
    have ha : v ∈ A := visible.mpr ⟨ht,he⟩
    exact mem_inter.mpr ⟨ha,Classical.byContradiction fun h =>
      hr ⟨_,hv,resting.mpr ⟨ht,hw,h⟩,ha⟩⟩
  exact ((reach (A ∩ U) B).finite_toSet.subset (fun _ h => from_path hx h hh)).not_infinite

def rare (T : World d) (p : unitInterval) (e : ℝ) (P : World d → Prop) :=
  pr T p (fun A => ¬P A) ≤ e

variable {e : ℝ}
theorem rare_grow {P Q : World d → Prop} (h : rare T p e P)
    (he : ∀ a, P a → Q a) : rare T p e Q :=
  (pm p fun a _ => mt (he a)).trans h

theorem dichotomy (hc : chamber T W U r) (he : 0 < e)
    (h : (law d p).real {η | barren x r η} ≤ e*e)
    (hx : x ∉ W) (ht : box x r ⊆ T)
    (hn : Disjoint (box x r) (rest T W U ∩ nearSet W)) :
    rare T p e (left W U (island W x r)) ∨
    rare T p e (right (rest T W U) U (island W x r)) := by
  let B := island W x r
  have hb : B ⊆ T \ W := fun i hi => mem_sdiff.mpr ⟨ht (dry hi).1,(dry hi).2⟩
  by_cases hf : Disjoint (box x r) W
  · let P := fun A => ¬left W U B A
    let Q := fun A => ¬right (rest T W U) U B A
    have hi := harris p P Q (fun _ _ h => mt (left_mono h (Subset.refl _)))
      (fun _ _ h => mt (right_mono h (Subset.refl _))) T
    rw [← window _ _ (fun a => P a ∧ Q a)] at hi
    have hj : pr T p P * pr T p Q ≤ e*e := hi.trans ((measureReal_mono
      (s₁:= cylinder T (fun a => P a ∧ Q a)) (s₂:= {η | barren x r η}) fun η hp z hz =>
        trap hc hb hp.1 hp.2 (all_island hf (box_mem.mpr hz))).trans h)
    by_cases hl : pr T p P ≤ e
    · exact Or.inl hl
    exact Or.inr (le_of_not_gt fun hr =>
      hj.not_gt (mul_lt_mul (lt_of_not_ge hl) (le_of_lt hr) he (nn p T P)))
  obtain ⟨y,hy,hm⟩ := island_edge hx hf
  have hu : y ∈ U := by
    by_contra hu
    exact disjoint_left.mp hn (dry hy).1 (mem_inter.mpr
      ⟨resting.mpr ⟨ht (dry hy).1,(dry hy).2,hu⟩,hm⟩)
  left
  unfold rare
  rw [comp,sure p _ (fun _ _ => ⟨_,start hy,hu,hm⟩)]
  linarith

end
end Shore
#print axioms Shore.dichotomy
