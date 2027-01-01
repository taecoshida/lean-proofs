module
public import Rounding
@[expose] public section

open Finset Real
open scoped Classical
namespace Nibble
noncomputable section
namespace Blocks
variable {m d k : ℕ}

abbrev Level (m d : ℕ) := {s : Finset (Fin m) // s.card = d}
def low (d : ℕ) (i : Level m k) : Finset (Level m d) := univ.filter (fun v => v.val ⊆ i.val)
def above (k : ℕ) (s : Finset (Fin m)) : Finset (Level m k) := univ.filter (fun i => s ⊆ i.val)

theorem level_card (m d : ℕ) : Fintype.card (Level m d) = m.choose d := by
  have e : (univ : Finset (Level m d)).image Subtype.val = univ.powersetCard d := by
    ext s
    simp [Level]
  rw [← card_univ,← card_image_of_injective _ Subtype.val_injective,e,card_powersetCard]
  simp

theorem size (i : Level m k) : (low d i).card = k.choose d := by
  have e : (low d i).image Subtype.val = i.val.powersetCard d := by
    ext s
    simp [low,Level,and_comm]
  rw [← card_image_of_injective _ Subtype.val_injective,e,card_powersetCard,i.property]

theorem above_size (s : Finset (Fin m)) (hs : s.card ≤ k) :
    (above k s).card = (m-s.card).choose (k-s.card) := by
  have e : (above k s).image Subtype.val =
      (univ.powersetCard k).filter (s ⊆ ·) := by
    ext i
    simp [above,Level,and_comm]
  rw [← card_image_of_injective _ Subtype.val_injective,e,
    card_filter_powersetCard_subset s univ k (subset_univ _) hs]
  simp

theorem degree (h : d ≤ k) (v : Level m d) :
    (star (low (k:=k) d) v).card = (m-d).choose (k-d) := by
  have e : star (low d) v = above k v.val := by ext i; simp [low,above]
  rw [e,above_size _ (by rw [v.property]; exact h),v.property]

theorem codegree (h : d < k) (u v : Level m d) (hne : u ≠ v) :
    (star (low (k:=k) d) u ∩ star (low d) v).card ≤
      (m-(d+1)).choose (k-(d+1)) := by
  have hh : ¬ u.val ⊆ v.val := fun hh =>
    hne (Subtype.ext (eq_of_subset_of_card_le hh (by rw [u.property,v.property])))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hh
  have he : (insert z v.val).card = d+1 := by rw [card_insert_of_notMem hz',v.property]
  have hs : star (low d) u ∩ star (low d) v ⊆ above k (insert z v.val) := by
    intro i hi
    simp only [mem_inter,star_mem,low,mem_filter,mem_univ,true_and] at hi
    exact mem_filter.mpr ⟨mem_univ _,insert_subset (hi.1 hz) hi.2⟩
  exact (card_le_card hs).trans_eq (by rw [above_size _ (by omega),he])

#print axioms degree
#print axioms codegree
end Blocks
end
end Nibble
