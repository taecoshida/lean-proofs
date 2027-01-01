module
public import Entrance
@[expose] public section

open Finset Ordered
open scoped Classical
namespace Unpin
noncomputable section
variable {n k d : ℕ} {U : Type} [Fintype U] {a : Fin n → Obs n Bool U} (p : unitInterval) (q : Prob U)


open PinnedSource
variable {e : Fin n ↪ Site d}

omit [Fintype U] in
theorem connection (ho : connectedOrder e) {W : Finset (Fin n)} (hw : linked e W)
    {x : State n Bool U} (h : ∃ w ∈ W, e w ∈ cluster (restored e k x) 0) :
    reaches (fun i => restricted k (grant e i)) x W := by
  intro S hs
  let η := restored e k (openedSet x S)
  let T := S.filter fun j => e j ∈ cluster η 0
  have ht : T ⊂ W := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) hs
  have step (j : Fin n) (hj : j ∈ W) (hj' : j ∉ S) (he : touches η (e j)) :
      ∃ i ∈ W, i ∉ S ∧ restricted k (grant e i) (openedSet x S) = 1 :=
    ⟨j,hj,hj',grant_of_touch ho _ he⟩
  obtain ⟨w,hw',hopen⟩ := h
  have hC : e w ∈ cluster η 0 := grows e k x S hopen
  by_cases hm : w ∈ S
  · obtain ⟨j,hj,hj',hp⟩ := hw T ht ⟨w,mem_filter.mpr ⟨hm,hC⟩⟩
    have touch : touches η (e j) := by
      rcases hp with h0|⟨u,hu,hn⟩
      · exact ⟨0,⟨0,rfl,by simp [η,restored,pin]⟩,h0⟩
      exact ⟨e u,(mem_filter.mp hu).2,hn⟩
    refine step j hj (fun hjs => hj' (mem_filter.mpr ⟨hjs,?_⟩)) touch
    obtain ⟨z,hz,hn⟩ := touch
    exact cluster_step hz hn (by simp [η,restored,pin,ho.1 j,field_at,force_val,openedSet,hjs])
  exact step w hw' hm (touched_of_open (ho.1 w) hC)

omit [Fintype U] in
theorem quiet (ha : ∀ i, blind i (a i)) (k : ℕ) (i : Fin n) :
    blind i (restricted k (a i)) := by
  intro x b
  by_cases hi : i.val < k
  · simp only [restricted,ignore _ _ hi]
  simp only [restricted,comm _ _ (le_of_not_gt hi)]
  exact ha i _ _

omit [Fintype U] in
theorem plain_restriction {f : Obs n Bool U} (h : plain f) (k : ℕ) :
    plain (restricted k f) := by
  intro y z he
  exact h _ _ (by funext j; simp only [force_val,he])

#print axioms connection
#print axioms quiet
end
end Unpin
