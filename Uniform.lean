module

public import Tuples
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
Vietoris chains at a strictly positive scale. Two close maps have the same
action. A finite chain has slack in the strict diameter bound, which lets
us contract it by finitely many close maps without increasing the scale.
-/
namespace VChain
open VChain.Frame
open scoped unitInterval
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
  {S : Set X} {T : Set Y} {r s : ℝ} {k : ℕ}

def fine (S : Set X) (r : ℝ) : Set (List X) :=
  {l | (∀ x ∈ l, x ∈ S) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < r}

theorem fine_down (S : Set X) (r : ℝ) : (tuples X).Down (fine S r) := by
  intro l m hl h
  change (m : List X) ⊆ l at h
  exact ⟨fun x hx => hl.1 x (h hx),fun x hx y hy => hl.2 x (h hx) y (h hy)⟩

theorem fine_nil (S : Set X) (r : ℝ) : ([] : List X) ∈ fine S r := by simp [fine]

theorem fine_sub {S' : Set X} (h : S ⊆ S') (e : r ≤ s) : fine S r ⊆ fine S' s :=
  fun _ hl => ⟨fun x hx => h (hl.1 x hx),fun x hx y hy => (hl.2 x hx y hy).trans_le e⟩

theorem confined {T : Set X} {l : List X} (hm : ∀ x ∈ l, x ∈ T)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y < r) : l ∈ fine T r :=
  ⟨hm,fun x hx y hy => hd x (hm x hx) y (hm y hy)⟩

theorem clustered {T : Set X} (ht : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y < r) : (tuples X).Fills (fine T r) := by
  obtain ⟨a,ha⟩ := ht
  apply cone_fills a
  intro l hl
  apply confined _ hd
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha
  · exact hl.1 x h

def SmallMap (S : Set X) (s : ℝ) (T : Set Y) (r : ℝ) (f : X → Y) : Prop :=
  Set.MapsTo f S T ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < s → dist (f x) (f y) < r

theorem SmallMap.onChains {f : X → Y} (hf : SmallMap S s T r f) :
    (tuples X).MapOn (fine S s) (tuples Y) (fine T r) (push f) := by
  apply push_map
  intro l hl
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact hf.1 (hl.1 a ha)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hf.2 a (hl.1 a ha) b (hl.1 b hb) (hl.2 a ha b hb)

def pairSet (f g : X → Y) (l : List X) : Set Y :=
  {y | ∃ x ∈ l, f x = y ∨ g x = y}

theorem pair_carrier {f g : X → Y} (hf : SmallMap S s T r f)
    (hg : SmallMap S s T r g)
    (hfg : ∀ x ∈ S, ∀ y ∈ S, dist x y < s → dist (f x) (g y) < r) :
    (tuples X).Carrier (fine S s) (tuples Y) (fine T r)
      (fun l => fine (pairSet f g l) r) := by
  constructor
  · exact fine_down S s
  · intro l m _ e
    change (m : List X) ⊆ l at e
    apply fine_sub _ le_rfl
    rintro _ ⟨x,hx,h⟩
    exact ⟨x,e hx,h⟩
  · intro l hl
    apply fine_sub _ le_rfl
    rintro _ ⟨x,hx,h|h⟩
    · subst_vars; exact hf.1 (hl.1 x hx)
    · subst_vars; exact hg.1 (hl.1 x hx)
  · exact fun _ _ => fine_nil _ _
  · intro l hl hn
    apply clustered
    · change (l : List X).length ≠ 0 at hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (show (l : List X) ≠ [] from
        fun e => hn (congrArg List.length e))
      exact ⟨f x,x,hx,.inl rfl⟩
    · rintro _ ⟨x,hx,hf'|hg'⟩ _ ⟨y,hy,hf''|hg''⟩ <;> subst_vars
      · exact hf.2 x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy)
      · exact hfg x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy)
      · rw [dist_comm]
        exact hfg y (hl.1 y hy) x (hl.1 x hx) (hl.2 y hy x hx)
      · exact hg.2 x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy)

theorem push_carried {P : List X → Set Y} {f : X → Y} (hf : SmallMap S s T r f)
    (h : ∀ l ∈ fine S s, ∀ x ∈ l, f x ∈ P l) :
    (tuples X).Carried (fine S s) (tuples Y) (fun l => fine (P l) r) (push f) := by
  intro l hl
  rw [tuple_b,push_letter,← tuple_b]
  apply gen _ (List.length_map f)
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h l hl x hx
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hf.2 a (hl.1 a ha) b (hl.1 b hb) (hl.2 a ha b hb)

/-- A finite chain has diameter strictly smaller than the allowed bound. -/
theorem shrink {z : Words X} (hr : 0 < r) (hz : z ∈ (tuples X).ch (fine S r) k) :
    ∃ s, 0 < s ∧ s < r ∧ z ∈ (tuples X).ch (fine S s) k := by
  classical
  unfold Frame.ch Frame.sp at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    change (l : List X) ∈ fine S r ∧ _ at hl
    let d := (l.toFinset ×ˢ l.toFinset).image (fun p => dist p.1 p.2)
    have hn : (insert 0 d).Nonempty := Finset.insert_nonempty _ _
    have ht : (insert 0 d).max' hn < r := by
      have h := Finset.max'_mem _ hn
      rcases Finset.mem_insert.mp h with he|he
      · exact he.trans_lt hr
      · obtain ⟨⟨x,y⟩,hp,e⟩ := Finset.mem_image.mp he
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
        exact e ▸ hl.1.2 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    obtain ⟨s,h₁,h₂⟩ := exists_between ht
    refine ⟨s,lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) h₁,h₂,
      gen ⟨hl.1.1,?_⟩ hl.2⟩
    intro x hx y hy
    exact lt_of_le_of_lt (Finset.le_max' (insert 0 d) (dist x y) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hx,List.mem_toFinset.mpr hy⟩,rfl⟩))) h₁
  | zero => exact ⟨r/2,half_pos hr,half_lt_self hr,Submodule.zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea,hx⟩ := hx
    obtain ⟨b,_,eb,hy⟩ := hy
    exact ⟨max a b,ha.trans_le (le_max_left _ _),max_lt ea eb,Submodule.add_mem _
      (inc (fine_sub Set.Subset.rfl (le_max_left _ _)) hx)
      (inc (fine_sub Set.Subset.rfl (le_max_right _ _)) hy)⟩
  | smul a _ _ hx =>
    obtain ⟨s,h,e,hx⟩ := hx
    exact ⟨s,h,e,Submodule.smul_mem _ a hx⟩

theorem steps {δ : ℝ} (hd : 0 < δ) (P : I → Prop) (h₀ : P 0)
    (next : ∀ a b, dist a b < δ → P a → P b) : P 1 := by
  obtain ⟨t,h0,hm,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a : I => Metric.ball a (δ/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos hd)⟩)
  have h (m : ℕ) : P (t m) := by
    induction m with
    | zero => rwa [h0]
    | succ m ih =>
      apply next (t m) _ _ ih
      obtain ⟨x,hx⟩ := hs m
      have e := hm (Nat.le_succ m)
      have h₁ := Metric.mem_ball.mp (hx (Set.left_mem_Icc.mpr e))
      have h₂ := Metric.mem_ball.mp (hx (Set.right_mem_Icc.mpr e))
      linarith [dist_triangle_right (t m) (t (m+1)) x]
  exact hn n le_rfl ▸ h n

theorem contract_fine (hr : 0 < r) (a : X) (ha : a ∈ S) (J : I → X → X)
    (h₀ : J 0 = fun _ => a) (h₁ : J 1 = id) (hm : ∀ t, Set.MapsTo (J t) S S)
    (hx : ∀ t x, x ∈ S → ∀ y ∈ S, dist (J t x) (J t y) ≤ dist x y)
    (ht : ∀ x ∈ S, ∀ t u, dist (J t x) (J u x) ≤ dist t u) :
    (tuples X).Fills (fine S r) := by
  intro k z hz hc
  obtain ⟨s,_,hs,hz'⟩ := shrink hr hz
  have small (t : I) : SmallMap S s S r (J t) :=
    ⟨hm t,fun x h y h' e => lt_of_le_of_lt (hx t x h y h') (e.trans hs)⟩
  let P (t : I) := ∃ b ∈ (tuples X).ch (fine S r) (k+1), del X b = push (J t) z
  have start : P 0 := by
    have hf : SmallMap S s {a} r (J 0) := by
      rw [h₀]
      exact ⟨fun _ _ => rfl,fun _ _ _ _ _ => by simpa using hr⟩
    have hz0 := hf.onChains.maps hz'
    have hc0 := hf.onChains.dmap hz'
    rw [hc,map_zero] at hc0
    have hfill : (tuples X).Fills (fine {a} r) := by
      apply clustered (Set.singleton_nonempty a)
      intro x h y h'
      rw [Set.mem_singleton_iff.mp h,Set.mem_singleton_iff.mp h',dist_self]
      exact hr
    obtain ⟨b,hb,eb⟩ := hfill hz0 hc0
    exact ⟨b,inc (fine_sub (Set.singleton_subset_iff.mpr ha) le_rfl) hb,eb⟩
  have finish : P 1 := by
    apply steps (sub_pos.mpr hs) P start
    rintro t u e ⟨b,hb,eb⟩
    have hfg : ∀ x ∈ S, ∀ y ∈ S, dist x y < s → dist (J u x) (J t y) < r := by
      intro x h y h' d
      linarith [dist_triangle (J u x) (J u y) (J t y), hx u x h y h', ht y h' u t,
        dist_comm t u]
    have car := pair_carrier (small u) (small t) hfg
    obtain ⟨w,hw,ew⟩ := car.diff (small u).onChains (small t).onChains
      (push_carried (small u) (fun _ _ x h => ⟨x,h,.inl rfl⟩))
      (push_carried (small t) (fun _ _ x h => ⟨x,h,.inr rfl⟩)) hz' hc
    refine ⟨w+b,Submodule.add_mem _ hw hb,?_⟩
    change del X w = _ at ew
    rw [map_add,ew,eb,sub_add_cancel]
  unfold P at finish
  rw [h₁,push_id,LinearMap.id_apply] at finish
  exact finish

/-- A continuous homotopy on a compact space induces equal maps from a
sufficiently fine scale into any prescribed positive scale. -/
theorem time_maps [CompactSpace X] (hr : 0 < r) (H : I × X → Y) (hH : Continuous H) :
    ∃ s > 0, ∀ a > 0, a ≤ s →
      ∃ hf : ∀ t : I, SmallMap Set.univ a Set.univ r (fun x => H (t,x)),
        ∀ k (z : (tuples X).Hom (fine Set.univ a) k),
          (hf 0).onChains.hom k z = (hf 1).onChains.hom k z := by
  obtain ⟨s,hs,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hH) r hr
  refine ⟨s,hs,fun a _ ha => ?_⟩
  have hf (t : I) : SmallMap Set.univ a Set.univ r (fun x => H (t,x)) := by
    refine ⟨fun _ _ => trivial,fun x _ y _ d => hh ?_⟩
    rw [Prod.dist_eq]
    simpa using d.trans_le ha
  refine ⟨hf,fun k z => ?_⟩
  apply steps hs (fun t => (hf 0).onChains.hom k z = (hf t).onChains.hom k z) rfl
  intro t u htu h
  apply h.trans
  have p := pair_carrier (hf t) (hf u) (fun x _ y _ d =>
    hh (by rw [Prod.dist_eq]; exact max_lt htu (d.trans_le ha)))
  exact p.equal (hf t).onChains (hf u).onChains
    (push_carried (hf t) (fun _ _ x hx => ⟨x,hx,.inl rfl⟩))
    (push_carried (hf u) (fun _ _ x hx => ⟨x,hx,.inr rfl⟩)) z

end
end VChain
#print axioms VChain.contract_fine
#print axioms VChain.time_maps
