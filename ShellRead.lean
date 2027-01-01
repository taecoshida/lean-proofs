module
public import OrdinaryLink
public import RadialIndex
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


abbrev Cube (n : ℕ) := State n Bool Unit

theorem located (h : Layout e r) (hk : 1 ≤ k) {i : Fin n}
    (ht : active k (rad (e i)) t)
    (hz : inside z (centerAt (e i) t) (depth (rad (e i)) t/2)) :
    ∃ j < i, e j = z := by
  have hl := earlier ht hz
  have hne : z ≠ 0 := by
    rintro rfl
    have hu := zero_center.mp (concat (flip (center_end (e i) t)) (flip hz) le_rfl)
    unfold depth at hu
    unfold active at ht
    omega
  have hm : z ∈ Set.range e := by
    rw [h.covers]
    exact ⟨hne,radius_le.mp (hl.le.trans (h.bound i))⟩
  obtain ⟨j,rfl⟩ := hm
  exact ⟨j,lt_of_not_ge (fun hij => hl.not_ge (h.sorted hij)),rfl⟩

theorem earlier_test (s : Selector d) (h : Layout e r) (hk : 8 ≤ k)
    {i j : Fin n} {a : ℕ} (ht : active k (rad (e i)) t) (ha : depth (rad (e i)) t ≤ a)
    (hj : ¬j < i ∨ (¬near (e j) 0 a ∧ ¬near (e j) (e i) a)) (X : Cube n) (b : Bool) :
    linksAt s (e i) t (field e (change X j b)) ↔ linksAt s (e i) t (field e X) := by
  apply linksAt_local s hk ht
  intro z hz
  obtain ⟨u,hu,rfl⟩ := located h (by omega) ht hz
  have hne : u ≠ j := by
    rintro rfl
    rcases hj with hn|⟨h₁,h₂⟩
    · exact hn hu
    exact (side ht hz (by omega) ha).elim h₁ h₂
  rw [field_at,field_at]
  exact Function.update_of_ne hne b X.1

open BoxTransfer in
theorem ordinary_test (s : Selector d) (h : Layout e r) (hk : 8 ≤ k)
    {i : Fin n} (ht : active k (rad (e i)) t) (ho : ordinary s k p) :
    E (iid n p) point (fun X => mark (¬ linksAt s (e i) t (field e X))) ≤
    budget d (depth (rad (e i)) t) / 2 := by
  let g := fun x : Fin n → Bool => mark (¬ linksAt s (e i) t (field e (x,())))
  have he : (fun η => g (sample e η)) =
      (fun η => mark (¬ linksAt s (e i) t η)) := by
    funext η
    unfold g
    have hl : linksAt s (e i) t (field e (sample e η,())) ↔ linksAt s (e i) t η := by
      apply linksAt_local s hk ht
      intro z hz
      obtain ⟨j,_,rfl⟩ := located h (by omega) ht hz
      rw [field_at]
      rfl
    rw [hl]
  have ht' := average p e g
  rw [he] at ht'
  change E (iid n p) point (fun X => g X.1) ≤ _
  rw [← ht']
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := span ht
  exact ho _ h₁ _ _ (center_move _ _) _ _ h₂ h₃ h₄ h₅

#print axioms earlier_test
#print axioms ordinary_test
end
end Links
