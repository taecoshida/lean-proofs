module
public import Percolation
@[expose] public section

/-! Pin sites by setting the indicated coordinates to true.
Closing the tested site removes that variable from the permission. -/
open MeasureTheory Filter
open scoped Classical
namespace PinnedSource
noncomputable section
variable {d : ℕ}
def pin (S : Finset (Site d)) (η : Config d) : Config d :=
  fun x => if x ∈ S then true else η x
def closedAt (S : Finset (Site d)) (x : Site d) (η : Config d) :=
  Function.update (pin S η) x false
def allowed (S : Finset (Site d)) (x : Site d) (η : Config d) :=
  ∃ s, s ∈ S ∧ ∃ y, y ∈ cluster (closedAt S x η) s ∧ x ∈ nbr y

def shell (U : Set (Site d)) := ⋃ x ∈ U, nbr x
theorem shell_finite {U : Set (Site d)} (h : U.Finite) : (shell U).Finite :=
  h.biUnion (fun x _ => nbr_finite x)

theorem walk_cover {η ξ : Config d} (S : Finset (Site d)) {s : Site d}
    (hs : s ∈ S) (h : ∀ z, ξ z = true → z ∈ S ∨ η z = true)
    {k : ℕ} {y : Site d} (hw : walk ξ s k y) :
    y ∈ S ∨ ∃ z ∈ shell (S : Set (Site d)), y ∈ cluster η z := by
  induction k generalizing y with
  | zero =>
    rw [walk] at hw
    exact Or.inl (hw.1 ▸ hs)
  | succ k ih =>
    rw [walk] at hw
    obtain ⟨⟨u,hu,huy⟩,hy⟩ := hw
    rcases h y hy with hS|ho
    · exact Or.inl hS
    right
    rcases ih hu with hu'|⟨z,hz,m,hm⟩
    · exact ⟨y,Set.mem_biUnion hu' huy,0,by rw [walk]; exact ⟨rfl,ho⟩⟩
    · exact ⟨z,hz,m+1,by rw [walk]; exact ⟨⟨u,hm,huy⟩,ho⟩⟩

theorem finite_permissions (S : Finset (Site d)) {η : Config d}
    (h : ∀ x, (cluster η x).Finite) : {x | allowed S x η}.Finite := by
  let U := shell (S : Set (Site d))
  have hu : U.Finite := shell_finite S.finite_toSet
  let W := (S : Set (Site d)) ∪ ⋃ z ∈ U, cluster η z
  have hw : W.Finite := S.finite_toSet.union (hu.biUnion (fun z _ => h z))
  apply (shell_finite hw).subset
  rintro x ⟨s,hs,y,⟨k,hk⟩,hy⟩
  have hb (z) (hz : closedAt S x η z = true) : z ∈ S ∨ η z = true := by
    by_cases hx : z = x
    · simp [closedAt,hx] at hz
    by_cases hm : z ∈ S
    · exact Or.inl hm
    exact Or.inr (by simpa [closedAt,pin,Function.update_of_ne hx,hm] using hz)
  have hmem : y ∈ W := by
    rcases walk_cover S hs hb hk with he|⟨z,hz,hm⟩
    · exact Or.inl he
    · exact Or.inr (Set.mem_biUnion hz hm)
  exact Set.mem_biUnion hmem hy

theorem permissions_ae (S : Finset (Site d)) (p : unitInterval) (ht : theta d p = 0) :
    ∀ᵐ η ∂law d p, ∀ᶠ x in cofinite, ¬ allowed S x η := by
  filter_upwards [finite_clusters p ht] with η hh
  exact (finite_permissions S hh).eventually_cofinite_notMem
end
end PinnedSource
#print axioms PinnedSource.finite_permissions
#print axioms PinnedSource.permissions_ae
