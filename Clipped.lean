module
public import RadialIndex
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


theorem towards (hne : x ≠ y) :
    ∃ z ∈ nbr x, dist1 (z-y) < dist1 (x-y) ∧
      ∀ w t, inside x w t → inside y w t → inside z w t := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  let b := decide (x i < y i)
  let s : Site d := Pi.single i (if b then 1 else -1)
  let z := x+s
  have hl : ((z-y) i).natAbs < ((x-y) i).natAbs := by
    simp only [z,s,b,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,decide_eq_true_eq]
    split <;> omega
  have he (j) (hj : j ≠ i) : z j = x j := by
    simp only [z,s,Pi.add_apply,Pi.single_eq_of_ne hj,add_zero]
  refine ⟨z,⟨(i,b),rfl⟩,?_,?_⟩
  · unfold dist1
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => ((x-y) j).natAbs)
      (mem_univ i)]
    exact Nat.add_lt_add_of_lt_of_le hl (le_of_eq (sum_congr rfl fun j hj => by
      simp only [Pi.sub_apply,he j (mem_erase.mp hj).1]))
  intro w t hx hy j
  by_cases hj : j = i
  · subst j
    have h := hx i
    have h' := hy i
    simp only [z,s,b,Pi.add_apply,Pi.single_eq_same,decide_eq_true_eq]
    split <;> omega
  rw [he j hj]
  exact hx j

theorem locate (h : Layout e r) {i : Fin n} (hi : 2*k < rad (e i))
    (hz : rad z ≤ r) (hw : inside z (e i) (2*k)) :
    ∃ j ∈ window e k i, e j = z := by
  have hn : z ≠ 0 := by
    rintro rfl
    exact hi.not_ge (zero_center.mp (flip hw))
  have hm : z ∈ Set.range e := by rw [h.covers];exact ⟨hn,radius_le.mp hz⟩
  obtain ⟨j,rfl⟩ := hm
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩

theorem clipped (h : Layout e r) {i : Fin n} (hi : 2*k < rad (e i)) :
    linked e (window e k i) := by
  intro T hT hne
  obtain ⟨j,hj,hj'⟩ := exists_of_ssubset hT
  obtain ⟨u,hu,hm⟩ := exists_min_image T (fun a => dist1 (e a - e j)) hne
  have hne' : e u ≠ e j := e.injective.ne (fun he => hj' (he ▸ hu))
  obtain ⟨z,hz,hl,hb⟩ := towards hne'
  obtain ⟨v,hv,rfl⟩ := locate h hi (zero_center.mp (hb 0 r
    (zero_center.mpr (h.bound u)) (zero_center.mpr (h.bound j))))
    (hb _ _ (mem_filter.mp (hT.1 hu)).2 (mem_filter.mp hj).2)
  exact ⟨v,hv,fun ht => hl.not_ge (hm v ht),Or.inr ⟨u,hu,hz⟩⟩

#print axioms clipped
end
end Links
