module
public import Clamp
@[expose] public section

open Finset Ordered Unpin PinnedSource
open scoped Classical
namespace Links
noncomputable section
variable {n k d r t V : ℕ} {x y z : Site d} {e : Fin n ↪ Site d} (p : unitInterval)


/-- A single local choice of a site at each center and depth. -/
structure Selector (d : ℕ) where
  site : Site d → ℕ → Config d → Site d
  close : ∀ u a η, inside (site u a η) u (a/4)
  localize : ∀ u a η ξ, (∀ y, inside y u (a/4) → η y = ξ y) → site u a η = site u a ξ

def trim (η : Config d) (x : Site d) (j : ℕ) : Config d :=
  fun z => if inside z x (j/2) then η z else false

def joint (s : Selector d) (x y : Site d) (a b j : ℕ) (η : Config d) :=
  s.site y b η ∈ cluster (trim η x j) (s.site x a η)

def linksAt (s : Selector d) (x : Site d) (t : ℕ) (η : Config d) :=
  joint s (centerAt x t) (centerAt x (t+1)) (scale (rad x) t)
    (scale (rad x) (t+1)) (depth (rad x) t) η

theorem joint_local {a b j : ℕ} (s : Selector d) (hj : 8 ≤ j)
    (ha : a ≤ j+1) (hb : b ≤ j+1) (hu : inside y x 1) {η ξ : Config d}
    (h : ∀ z, inside z x (j/2) → η z = ξ z) :
    joint s x y a b j η ↔ joint s x y a b j ξ := by
  have hs := s.localize x a η ξ fun z hz => h z (fun i => by have := hz i; omega)
  have ht := s.localize y b η ξ fun z hz => h z (concat hz hu (by omega))
  have he : trim η x j = trim ξ x j := by
    funext z
    unfold trim
    split
    next hz => exact h z hz
    rfl
  rw [joint,joint,he,hs,ht]

theorem linksAt_local (s : Selector d) (hk : 8 ≤ k) (ht : active k (rad x) t)
    {η ξ : Config d} (h : ∀ z, inside z (centerAt x t) (depth (rad x) t / 2) → η z = ξ z) :
    linksAt s x t η ↔ linksAt s x t ξ := by
  obtain ⟨h₁,_,h₂,_,h₃⟩ := span ht
  exact joint_local s (hk.trans h₁) h₂ h₃ (center_move x t) h

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_bit (P : Prop) : mark P = 0 ∨ mark P = 1 := by
  unfold mark; split <;> simp

theorem mark_pos (P : Prop) : 0 ≤ mark P := by
  rcases mark_bit P with h|h <;> simp [h]

def quota (j : ℕ) : ℝ := 1 / (2*((j:ℝ)+1))
def colors (d j : ℕ) : ℕ := (6*j+1)^d + (3*j+1)^d
def budget (d j : ℕ) := (quota j - quota (j+1))^2 / (colors d j:ℝ)

theorem budget_pos (d j : ℕ) : 0 ≤ budget d j := by unfold budget; positivity

/-- The percolation input involves a single pair of adjacent centers,
without pins, finite-volume dynamics or any spectral inequality. -/
def ordinary (s : Selector d) (k : ℕ) (p : unitInterval) :=
  ∀ j ≥ k, ∀ x y, inside y x 1 → ∀ a b, j ≤ a → a ≤ j+1 → j ≤ b → b ≤ j+1 →
    (∫ η, mark (¬ joint s x y a b j η) ∂law d p) ≤ budget d j / 2

theorem budget_sum (d r : ℕ) : penalty d (fun j : Fin r => j.val)
    (fun j => budget d j.val) ≤ 1/2 := by
  have h (j : ℕ) : Real.sqrt ((colors d j:ℝ) * budget d j) = quota j - quota (j+1) := by
    have hc : (0:ℝ) < colors d j := by unfold colors; positivity
    have hq : quota (j+1) ≤ quota j := by
      unfold quota
      gcongr
      omega
    rw [budget,mul_div_cancel₀ _ hc.ne',Real.sqrt_sq (sub_nonneg.mpr hq)]
  change (∑ j : Fin r, Real.sqrt ((colors d j.val:ℝ) * budget d j.val)) ≤ 1/2
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => quota j - quota (j+1)),sum_range_sub']
  exact (sub_le_self _ (by unfold quota; positivity)).trans_eq (by norm_num [quota])

#print axioms linksAt_local
#print axioms budget_sum
end
end Links
