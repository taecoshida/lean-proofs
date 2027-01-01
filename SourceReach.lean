module
public import ShellRead
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


theorem through {η ξ : Config d} (h : ∀ z, η z = true → ξ z = true)
    (hx : x ∈ cluster ξ 0) (hy : y ∈ cluster η x) : y ∈ cluster ξ 0 := by
  obtain ⟨t,ht⟩ := hy
  induction t generalizing y with
  | zero => exact ht.1 ▸ hx
  | succ t ih =>
    obtain ⟨⟨u,hu,hn⟩,hop⟩ := ht
    exact cluster_step (ih hu) hn (h _ hop)

theorem root_open (e : Fin n ↪ Site d) (k : ℕ) (X : Cube n) :
    0 ∈ cluster (restored e k X) 0 :=
  ⟨0,rfl,by simp [restored,pin]⟩

theorem prefix_open (h : Layout e r) (X : Cube n) (a : ℕ) :
    ∀ t : ℕ, ∀ i : Fin n, i.val < t → i.val < a → e i ∈ cluster (restored e a X) 0 := by
  intro t
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi ha
    have hop : restored e a X (e i) = true := by
      simp [restored,pin,h.order.1 i,field_at,force_val,ha]
    rcases h.order.2 i with hn|⟨j,hj,hn⟩
    · exact cluster_step (root_open e a X) hn hop
    exact cluster_step (ih j (by omega) (by omega)) hn hop

def count (n d k : ℕ) := min (volume d k) n

theorem start_open (h : Layout e r) (X : Cube n) (hk : 2*k ≤ r) (hx : rad x ≤ 2*k) :
    x ∈ cluster (restored e (count n d k) X) 0 := by
  by_cases he : x = 0
  · rw [he]; exact root_open _ _ _
  have hm : x ∈ Set.range e := by
    rw [h.covers]
    exact ⟨he,radius_le.mp (hx.trans hk)⟩
  obtain ⟨i,rfl⟩ := hm
  exact prefix_open h X _ n i i.isLt (early h i hx)

theorem preserved (h : Layout e r) (hk : 1 ≤ k) (X : Cube n) {i : Fin n}
    (ht : active k (rad (e i)) t) (a : ℕ) :
    ∀ z, trim (field e X) (centerAt (e i) t) (depth (rad (e i)) t) z = true →
      restored e a X z = true := by
  intro z hz
  unfold trim at hz
  split at hz
  next hb =>
    obtain ⟨j,_,rfl⟩ := located h hk ht hb
    rw [field_at] at hz
    simp [restored,pin,h.order.1 j,field_at,force_val,hz]
  contradiction

#print axioms start_open
#print axioms preserved
end
end Links
