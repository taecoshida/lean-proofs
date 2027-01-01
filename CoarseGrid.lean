module
public import SingleBox
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}

def indexAt (t : ℕ) (x : Site d) : Site d := fun i => x i / (t:ℤ)
def embed (t : ℕ) (u : Site d) : Site d := fun i => t * u i
def snap (t : ℕ) (x : Site d) := embed t (indexAt t x)

theorem snap_near (ht : 1 ≤ t) (x : Site d) : inside (snap t x) x t := by
  intro i
  have hp : 0 < (t:ℤ) := by omega
  have he := Int.emod_add_mul_ediv (x i) t
  have hn := Int.emod_nonneg (x i) hp.ne'
  have hl := Int.emod_lt_of_pos (x i) hp
  simp only [snap,embed,indexAt]
  omega

theorem coarse_near (ht : 1 ≤ t) (h : inside y x (n*t)) :
    inside (indexAt t y) (indexAt t x) n := by
  intro i
  have hp : 0 < (t:ℤ) := by omega
  have he := h i
  have step (a b : ℤ) (ha : a ≤ b + (↑(n*t:ℕ):ℤ)) : a / t ≤ b / t + n := by
    rw [Nat.cast_mul,mul_comm] at ha
    exact (Int.ediv_le_ediv hp ha).trans_eq (Int.add_mul_ediv_left _ _ hp.ne')
  have h₁ := step (x i) (y i) (by omega)
  have h₂ := step (y i) (x i) (by omega)
  unfold indexAt
  omega

def grid (x : Site d) (n t : ℕ) := (box (indexAt t x) n).image (embed t)

theorem on_grid (ht : 1 ≤ t) (h : inside y x (n*t)) :
    snap t y ∈ grid x n t :=
  mem_image.mpr ⟨_,box_mem.mpr (coarse_near ht h),rfl⟩

theorem grid_size (x : Site d) (n t : ℕ) : #(grid x n t) ≤ (2*n+1)^d :=
  card_image_le.trans (box_size _ _)

theorem link_shift (hr : 2 ≤ r) (hy : inside y x (3*r))
    (hx : acceptable x r η) (hy' : acceptable y r η) :
    pick y r (clip η y (2*r)) ∈ cluster (clip η x (2*(4*r))) (pick x r (clip η x (2*r))) := by
  by_contra hn
  apply hx.2
  exact ⟨_,fun i => (pick_near x r _ i).trans (by omega),
    bigger (fun _ h => h) (picked hx.1) (by omega),
    _,concat (pick_near y r _) hy (by omega),
    bigger (fun _ h => h) (picked hy'.1) (by omega), hn⟩

def meshBlock (d : ℕ) (hr : 2 ≤ r) : Block d (17*r) where
  pick u ω := pick (snap r u) r (clip ω (snap r u) (2*r))
  good u := acceptable (snap r u) r
  near u _ := concat (pick_near _ _ _) (snap_near (by omega) u) (by omega)
  read u ω ν h := by
    apply congrArg (pick _ _)
    funext z
    unfold clip
    split
    next hz => exact h z (concat hz (snap_near (by omega) u) (by omega))
    rfl
  localGood u ω ν h := local_acceptable fun z hz =>
    h z (concat hz (snap_near (by omega) u) (by omega))
  join u v ω hv hu hv' := by
    have hi : inside (snap r v) (snap r u) (3*r) :=
      concat (snap_near (by omega) v) (concat hv (Links.flip (snap_near (by omega) u))
        le_rfl) (by omega)
    apply enlarge _ _ (link_shift hr hi hu hv')
    intro z hz
    obtain ⟨he,hg⟩ := clip_inside hz
    exact (ite_eq_left (concat he (snap_near (by omega) u) (show 2*(4*r)+r ≤ 17*r by omega))).trans hg

end
end Renormalization
#print axioms Renormalization.meshBlock
