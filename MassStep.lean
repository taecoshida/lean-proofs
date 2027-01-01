module
public import CoarseGrid
@[expose] public section

open Finset Ordered Unpin PinnedSource Links MeasureTheory BoxTransfer
open scoped Classical
namespace Renormalization
noncomputable section
variable {d t r j n : ℕ} {x y z : Site d} {η ξ : Config d}


variable (p : unitInterval) (B : Block d t)

def cushion : Block d (3*t) where
  pick := B.pick
  good := B.good
  near x ω i := (B.near x ω i).trans (by omega)
  read x ω ν h := B.read _ _ _ fun z hz => h z fun i => (hz i).trans (by omega)
  localGood x ω ν h := B.localGood _ _ _ fun z hz => h z fun i => (hz i).trans (by omega)
  join x y ω hy hx hy' := by
    apply enlarge _ _ (B.join _ _ _ hy hx hy')
    intro z hz
    obtain ⟨he,hg⟩ := clip_inside hz
    simp only [clip,ite_eq_left (show inside z x (3*t) from fun i => (he i).trans (by omega)),hg]

def wideBlock : Block d (2*t) where
  pick := B.pick
  good x ω := ∀ z, inside z x t → B.good z ω
  near x ω i := (B.near x ω i).trans (by omega)
  read x ω ν h := B.read _ _ _ fun z hz => h z fun i => (hz i).trans (by omega)
  localGood x ω ν h := forall_congr' fun z => forall_congr' fun hz =>
    B.localGood _ _ _ fun w hw => h w (concat hw hz (by omega))
  join x y ω hy hx hy' := by
    apply enlarge _ _ (B.join _ _ _ hy (hx _ (selfIn x _)) (hy' _ (selfIn y _)))
    intro z hz
    obtain ⟨he,hg⟩ := clip_inside hz
    simp only [clip,ite_eq_left (show inside z x (2*t) from fun i => (he i).trans (by omega)),hg]

def massLE (v : ℝ) := ∀ x, (law d p).real (fail (wideBlock B) x) ≤ v

theorem mass_start (hr : 2 ≤ r) :
    massLE p (meshBlock d hr) ((35:ℝ)^d * testProbability d r p) := by
  intro x
  rw [test_law]
  have he : (law d p).real (fail (wideBlock (meshBlock d hr)) x) ≤
      (#(grid x 17 r):ℝ) * (law d p).real (origin d r) := by
    apply failure_union p _ (fun z => {η | ¬acceptable z r η})
    · intro ω h
      change ¬∀ y, inside y x (17*r) → acceptable (snap r y) r ω at h
      push Not at h
      obtain ⟨y,hy,hb⟩ := h
      exact ⟨_,on_grid (by omega) hy,hb⟩
    exact fun i _ => (stationary p i r).le
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast grid_size x 17 r)
    measureReal_nonneg)

def advance (hd : 2 ≤ d) (ht : 1 ≤ t) : Block d (64*(3*t)) := by
  exact liftBlock hd (by omega) (cushion B)

theorem mass_square (hd : 2 ≤ d) (ht : 1 ≤ t) {v : ℝ} (hv : massLE p B v) :
    massLE p (advance B hd ht) (((577:ℝ)^d * 577^d) * (v*v)) := by
  intro x
  let S := grid x 288 t
  have hm : (law d p).real (fail (wideBlock (advance B hd ht)) x) ≤
      (#(S ×ˢ S):ℝ) * (v*v) := by
    apply failure_union p _ (pair (wideBlock B))
    · intro η h
      change ¬∀ y, inside y x (64*(3*t)) → sparse (cushion B) y η at h
      unfold sparse at h
      push Not at h
      obtain ⟨y,hy,u,w,hu,hw,hbu,hbw,hfar⟩ := h
      have hpu := snap_near ht u
      have hpw := snap_near ht w
      refine ⟨(snap t u,snap t w),mem_product.mpr
        ⟨on_grid ht (concat hu hy (by omega)),on_grid ht (concat hw hy (by omega))⟩,?_⟩
      have he : ¬inside (snap t u) (snap t w) (2*(2*t)) := fun h' =>
        hfar (concat (Links.flip hpu) (concat h' hpw le_rfl) (by omega))
      simp only [pair,ite_eq_right he]
      exact ⟨fun h' => hbu (h' u (Links.flip hpu)),fun h' => hbw (h' w (Links.flip hpw))⟩
    intro i _
    unfold pair
    split
    · rw [measureReal_empty]; exact mul_self_nonneg _
    next hn =>
      rw [disjoint_failure p _ hn]
      exact mul_le_mul (hv _) (hv _) measureReal_nonneg (measureReal_nonneg.trans (hv 0))
  rw [card_product,Nat.cast_mul] at hm
  have hs : (#S:ℝ) ≤ 577^d := by exact_mod_cast grid_size x 288 t
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hs)
    (mul_self_nonneg _))
end
end Renormalization
#print axioms Renormalization.mass_square
