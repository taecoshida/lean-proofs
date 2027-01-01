module
public import BoxLaw
@[expose] public section

/-! Translate the cube to one pin of S. The other pins, connected
or not, can only increase permission at a site that is still free. -/
open Finset PinnedSource Ordered
open scoped Classical
namespace BoxTransfer
noncomputable section
variable {n d : ℕ}

def shift (e : Fin n ↪ Site d) (s : Site d) : Fin n ↪ Site d :=
  ⟨fun i => e i + s, fun _ _ h => e.injective (add_right_cancel h)⟩
theorem shift_walk (η ξ : Config d) (a : Site d)
    (h : ∀ x, η x = true → ξ (x+a) = true) (x y : Site d) (k : ℕ)
    (hw : walk η x k y) : walk ξ (x+a) k (y+a) := by
  induction k generalizing y with
  | zero =>
    rw [walk] at hw ⊢
    exact ⟨congrArg (· + a) hw.1,h y hw.2⟩
  | succ k ih =>
    rw [walk] at hw ⊢
    obtain ⟨⟨z,hz,⟨i,rfl⟩⟩,he⟩ := hw
    exact ⟨⟨z+a,ih z hz,⟨i,add_right_comm _ _ _⟩⟩,h _ he⟩

variable {s : Site d} {S : Finset (Site d)} (e : Fin n ↪ Site d)

theorem opened (hs : s ∈ S) (η : Config d) (i : Fin n) (z : Site d)
    (h : closedAt {0} (e i) (field e (sample (shift e s) η,())) z = true) :
    closedAt S (shift e s i) η (z+s) = true := by
  have hn : z ≠ e i := by intro he; simp [he,closedAt] at h
  have hz : z+s ≠ shift e s i := (fun he => hn (add_right_cancel he))
  rw [closedAt,Function.update_of_ne hn,pin] at h
  rw [closedAt,Function.update_of_ne hz,pin]
  split
  · rfl
  next hnot =>
    have he : z ∉ ({0} : Finset (Site d)) := by
      intro hh; rw [mem_singleton.mp hh,zero_add] at hnot; contradiction
    rw [ite_eq_right he] at h
    by_cases hx : ∃ j, e j = z
    · obtain ⟨j,rfl⟩ := hx
      rw [field_at] at h
      exact h
    simp [field,hx] at h

theorem grants (hs : s ∈ S) (η : Config d) (i : Fin n) :
    grant e i (sample (shift e s) η,()) ≤ permission S (shift e s i) η := by
  have imp : allowed {0} (e i) (field e (sample (shift e s) η,())) → allowed S (shift e s i) η := by
    rintro ⟨a,ha,z,⟨k,hk⟩,⟨j,hj⟩⟩
    rw [mem_singleton.mp ha] at hk
    have hh := shift_walk _ _ s (opened e hs η i) _ _ _ hk
    rw [zero_add] at hh
    refine ⟨s,hs,z+s,⟨k,hh⟩,j,?_⟩
    change z+s+Pi.single j.1 (if j.2 then 1 else -1) = e i + s
    rw [add_right_comm]; exact congrArg (· + s) hj
  unfold grant permission
  split_ifs <;> norm_num
  tauto
end
end BoxTransfer
#print axioms BoxTransfer.grants
