module

public import Fill
public import Boxes

@[expose] public section

/-! Small singular chains on a standard simplex are acyclic, with no loss
of scale. A fixed cycle admits a strict margin for moving its simplices. -/
namespace VChain.Sing
open VChain.Frame Convexity
open scoped unitInterval
noncomputable section
variable {X : Type} [MetricSpace X] {k m : ℕ} {r s : ℝ}

def mesh (X : Type) [MetricSpace X] (r : ℝ) : Set (Cell X) :=
  {p | ∃ b < r, ∀ x ∈ imageOf p, ∀ y ∈ imageOf p, dist x y < b}

theorem mesh_down (X : Type) [MetricSpace X] (r : ℝ) : (sing X).Down (mesh X r) := by
  rintro p q ⟨b,hb,h⟩ e
  change imageOf q ⊆ imageOf p at e
  exact ⟨b,hb,fun x hx y hy => h x (e hx) y (e hy)⟩

theorem mesh_nil (X : Type) [MetricSpace X] (r : ℝ) : (sing X).base ∈ mesh X r := by
  refine ⟨r-1,by linarith,?_⟩
  rintro _ ⟨x,_⟩
  exact (dm_empty x).elim

theorem mesh_mono (h : s ≤ r) : mesh X s ⊆ mesh X r := by
  rintro p ⟨b,hb,e⟩
  exact ⟨b,hb.trans_le h,e⟩

theorem mesh_bound {p : Cell X} (hp : p ∈ mesh X r) :
    ∀ x ∈ imageOf p, ∀ y ∈ imageOf p, dist x y < r := by
  obtain ⟨b,hb,e⟩ := hp
  exact fun x hx y hy => (e x hx y hy).trans hb

theorem margin {z : Group X} (hr : 0 < r) (hz : z ∈ (sing X).ch (mesh X r) k) :
    ∃ s, 0 < s ∧ s < r ∧ z ∈ (sing X).ch (mesh X s) k := by
  unfold Frame.ch Frame.sp at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,⟨⟨b,hb,e⟩,hi⟩,rfl⟩ := h
    obtain ⟨s,hs,le⟩ := exists_between (max_lt hr hb)
    exact ⟨s,(le_max_left _ _).trans_lt hs,le,gen ⟨b,(le_max_right _ _).trans_lt hs,e⟩ hi⟩
  | zero => exact ⟨r/2,half_pos hr,half_lt_self hr,Submodule.zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea,hx⟩ := hx
    obtain ⟨b,_,eb,hy⟩ := hy
    exact ⟨max a b,ha.trans_le (le_max_left _ _),max_lt ea eb,Submodule.add_mem _
      (inc (mesh_mono (le_max_left _ _)) hx) (inc (mesh_mono (le_max_right _ _)) hy)⟩
  | smul a _ _ hx =>
    obtain ⟨s,h,e,hx⟩ := hx
    exact ⟨s,h,e,Submodule.smul_mem _ a hx⟩

theorem mesh_map {Y : Type} [MetricSpace Y] (f : C(X,Y))
    (h : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : s ≤ r) :
    (sing X).MapOn (mesh X s) (sing Y) (mesh Y r) (move f) := by
  apply move_map
  rintro p ⟨b,hb,e⟩
  refine ⟨b,hb.trans_le hs,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact lt_of_le_of_lt (h _ _) (e _ ⟨x,rfl⟩ _ ⟨y,rfl⟩)

def twoImages (a : Dm m) (t u : I) (p : Cell (Dm m)) : Set (Dm m) :=
  {y | ∃ x ∈ imageOf p, stepMap a t x = y ∨ stepMap a u x = y}

theorem box_carrier (a : Dm m) (hs : 0 < s) (_hr : s < r) (t u : I)
    (htu : dist t u < r-s) :
    (sing (Dm m)).Carrier (mesh (Dm m) s) (sing (Dm m)) (mesh (Dm m) r)
      (fun p => inside (box (twoImages a t u p))) := by
  constructor
  · exact mesh_down _ _
  · intro p q _ e w h
    apply Set.Subset.trans h
    apply box_mono
    rintro _ ⟨x,hx,hx'⟩
    exact ⟨x,e hx,hx'⟩
  · intro p hp w hw
    obtain ⟨b,hb,br⟩ := exists_between (show s + dist t u < r by linarith)
    refine ⟨b,br,fun x hx y hy => ?_⟩
    have e := mesh_bound hp
    have cross (x) (hx : x ∈ imageOf p) (y) (hy : y ∈ imageOf p) :
        dist (stepMap a t x) (stepMap a u y) < b := by
      linarith [dist_triangle (stepMap a t x) (stepMap a t y) (stepMap a u y),
        step_dist a x y t,step_time a y t u,e _ hx _ hy]
    have hb' : s < b := by linarith [dist_nonneg (x := t) (y := u)]
    apply box_diam (S := twoImages a t u p) (hs.trans hb') _ x (hw hx) y (hw hy)
    rintro _ ⟨v,hv,rfl|rfl⟩ _ ⟨w,hw,rfl|rfl⟩
    · exact (step_dist a v w t).trans_lt ((e _ hv _ hw).trans hb')
    · exact cross v hv w hw
    · rw [dist_comm]; exact cross w hw v hv
    · exact (step_dist a v w u).trans_lt ((e _ hv _ hw).trans hb')
  · rintro p _ _ ⟨x,_⟩
    exact (dm_empty x).elim
  · rintro ⟨j,p⟩ _ hn
    change j ≠ 0 at hn
    let x : Dm j := StdSimplex.single ⟨0,Nat.pos_of_ne_zero hn⟩
    let _ := box_contract (S := twoImages a t u ⟨j,p⟩)
      ⟨_,p x,⟨x,rfl⟩,.inl rfl⟩
    exact inside_fills _

theorem move_carried {S : Set (Cell X)} {P : Cell X → Set X} (f : C(X,X))
    (h : ∀ p ∈ S, ∀ x ∈ imageOf p, f x ∈ P p) :
    (sing X).Carried S (sing X) (fun p => inside (P p)) (move f) := by
  rintro ⟨i,p⟩ hp
  rw [sing_b]
  change move f (atom p) ∈ _
  rw [move_atom]
  apply atom_mem
  rintro _ ⟨x,rfl⟩
  exact h _ hp (p x) ⟨x,rfl⟩

theorem mesh_fills (a : Dm m) (hr : 0 < r) : (sing (Dm m)).Fills (mesh (Dm m) r) := by
  intro k z hz hc
  obtain ⟨s,hs,h,hz'⟩ := margin hr hz
  let P (t : I) := ∃ w ∈ (sing (Dm m)).ch (mesh (Dm m) r) (k+1),
    bd (Dm m) w = move (stepMap a t) z
  have start : P 0 := by
    let S : Set (Dm m) := {a}
    have hm : move (stepMap a 0) z ∈ (sing (Dm m)).ch (inside S) k := by
      refine move_ch _ ?_ hz
      rintro p _ _ ⟨x,rfl⟩
      exact Set.mem_singleton_iff.mpr (line_zero _ _)
    have he : bd (Dm m) (move (stepMap a 0) z) = 0 := by
      change bd (Dm m) z = 0 at hc
      rw [move_bd,hc,map_zero]
    have hi : inside S ⊆ mesh (Dm m) r := by
      intro p hp
      refine ⟨r/2,half_lt_self hr,fun x hx y hy => ?_⟩
      rw [Set.mem_singleton_iff.mp (hp hx),Set.mem_singleton_iff.mp (hp hy),dist_self]
      exact half_pos hr
    obtain ⟨w,hw,ew⟩ := inside_fills ({a} : Set (Dm m)) hm he
    exact ⟨w,inc hi hw,ew⟩
  have finish : P 1 := by
    apply steps (sub_pos.mpr h) P start
    rintro t u e ⟨w,hw,ew⟩
    have ca := box_carrier a hs h u t (by rwa [dist_comm])
    obtain ⟨v,hv,ev⟩ := ca.diff
      (mesh_map (stepMap a u) (fun x y => step_dist a x y u) h.le)
      (mesh_map (stepMap a t) (fun x y => step_dist a x y t) h.le)
      (move_carried _ (fun p _ x hx => box_contains _ ⟨x,hx,.inl rfl⟩))
      (move_carried _ (fun p _ x hx => box_contains _ ⟨x,hx,.inr rfl⟩)) hz' hc
    refine ⟨v+w,Submodule.add_mem _ hv hw,?_⟩
    change bd (Dm m) v = _ at ev
    rw [map_add,ev,ew,sub_add_cancel]
  unfold P at finish
  rw [show stepMap a 1 = ContinuousMap.id _ by ext x : 1; exact line_one _ _,move_id] at finish
  exact finish

end
end VChain.Sing
#print axioms VChain.Sing.mesh_fills
