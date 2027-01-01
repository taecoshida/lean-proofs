module
public import Bulk
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Seeds
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p u : unitInterval}

theorem back (h : y ∈ cluster η x) : x ∈ cluster η y := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing y with
  | zero => rw [walk] at hm; exact ⟨0,hm.1.symm,hm.1.symm ▸ hm.2⟩
  | succ m ih =>
    obtain ⟨⟨z,hz,⟨⟨i,b⟩,rfl⟩⟩,ho⟩ := hm
    have hz' := ih hz
    refine splice ⟨1,⟨_,⟨rfl,ho⟩,⟨(i,!b),?_⟩⟩,first_open hz'⟩ hz'
    cases b <;> simp [add_assoc,← Pi.single_add]

def serial (S : Finset (Site d)) (x : Site d) : ℕ :=
  if h : x ∈ S then (S.equivFin ⟨x,h⟩).val else 0

def labels (S : Finset (Site d)) (η : Config d) : Finset (Site d) :=
  S.filter fun i => ∀ j ∈ S, j ∈ cluster η i → serial S i ≤ serial S j

theorem labels_anti (S : Finset (Site d)) : Antitone (labels S) := by
  intro η ξ he i hi
  simp only [labels,mem_filter] at hi ⊢
  exact ⟨hi.1,fun j hj h => hi.2 j hj (enlarge (fun v hv =>
    le_antisymm (by cases ξ v <;> decide) (hv ▸ he v)) i h)⟩

theorem label_at {S : Finset (Site d)} (h : x ∈ S) (hx : η x = true) :
    ∃ y ∈ labels S η, y ∈ cluster η x := by
  let V := S.filter fun v => v ∈ cluster η x
  have hv : x ∈ V := mem_filter.mpr ⟨h,⟨0,rfl,hx⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image V (serial S) ⟨x,hv⟩
  obtain ⟨hy',hyx⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨hy',fun j hj he => hm _ (mem_filter.mpr ⟨hj,splice hyx he⟩)⟩,hyx⟩

theorem label_unique {S : Finset (Site d)} (hx : x ∈ labels S η)
    (hy : y ∈ labels S η) (he : y ∈ cluster η x) : x = y := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,g⟩ := mem_filter.mp hy
  have ha := le_antisymm (h _ hy he) (g _ hx (back he))
  rw [serial,dite_eq_left hx,serial,dite_eq_left hy] at ha
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext ha))

theorem loses_label {S : Finset (Site d)} (hm : η ≤ ξ)
    (hx : x ∈ S) (hy : y ∈ S) (ox : η x = true) (oy : η y = true)
    (hd : y ∉ cluster η x) (hc : y ∈ cluster ξ x) :
    #(labels S ξ) < #(labels S η) := by
  obtain ⟨a,ha,hax⟩ := label_at hx ox
  obtain ⟨b,hb,hby⟩ := label_at hy oy
  have inc (v : Site d) (hv : η v = true) : ξ v = true := by
    have hl := hm v
    simp [hv] at hl
    exact le_antisymm (by cases ξ v <;> decide) hl
  apply card_lt_card
  refine ⟨labels_anti S hm,fun h => hd ?_⟩
  have he := label_unique (h ha) (h hb) (splice (back (enlarge inc x hax))
    (splice hc (enlarge inc y hby)))
  exact splice (he ▸ hax : b ∈ cluster η x) (back hby)

end
end Seeds
#print axioms Seeds.loses_label
