module

public import Mathlib.Topology.Homotopy.Contractible
public import SingularFrame
public import Uniform
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-! Control of the mesh in each standard simplex. The intersection with
a coordinate box is contractible and the coordinate box construction is
monotone and does not increase diameter in the sup metric. -/
namespace VChain.Sing
noncomputable section
open Convexity
open scoped unitInterval
variable {k : ℕ} {r s : ℝ}

scoped instance dmMetric (k : ℕ) : MetricSpace (Dm k) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).comapMetricSpace _

theorem dcoord (x y : Dm k) : dist x y =
    dist (fun i => x.weights i) (fun i => y.weights i) := rfl

theorem face_dist (i : Fin (k+1)) (x y : Dm k) :
    dist (faceMap i x) (faceMap i y) ≤ dist x y := by
  rw [dcoord,dcoord x y]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  change dist (x.weights.mapDomain i.succAbove j) (y.weights.mapDomain i.succAbove j) ≤ _
  by_cases h : j ∈ Set.range i.succAbove
  · obtain ⟨u,rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := i)),
      Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := i))]
    exact dist_le_pi_dist _ _ _
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h,Finsupp.mapDomain_of_notMem_range _ _ h,
      dist_self]
    exact dist_nonneg

def line (a x : Dm k) (t : I) : Dm k :=
  convexCombPair (1-(t:ℝ)) (t:ℝ) (unitInterval.one_sub_nonneg t) t.property.1
    (by ring) a x

theorem line_coord (a x : Dm k) (t : I) (i : Fin k) :
    (line a x t).weights i = (1-(t:ℝ))*a.weights i + (t:ℝ)*x.weights i := by
  simp [line]

@[simp] theorem line_zero (a x : Dm k) : line a x 0 = a := by ext i; simp [line_coord]
@[simp] theorem line_one (a x : Dm k) : line a x 1 = x := by ext i; simp [line_coord]

theorem line_cont {A : Type} [TopologicalSpace A] (a : Dm k) (f : A → Dm k) (t : A → I)
    (hf : Continuous f) (ht : Continuous t) : Continuous (fun p => line a (f p) (t p)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,line_coord]
  fun_prop

def stepMap (a : Dm k) (t : I) : C(Dm k,Dm k) :=
  ⟨fun x => line a x t,line_cont a id (fun _ => t) continuous_id continuous_const⟩

theorem step_dist (a x y : Dm k) (t : I) :
    dist (stepMap a t x) (stepMap a t y) ≤ dist x y := by
  rw [dcoord,dcoord x y]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply le_trans _ (dist_le_pi_dist (fun j => x.weights j) (fun j => y.weights j) i)
  simp only [stepMap,ContinuousMap.coe_mk,line_coord,Real.dist_eq,add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.property.2

theorem step_time (a x : Dm k) (t u : I) :
    dist (stepMap a t x) (stepMap a u x) ≤ dist t u := by
  rw [dcoord]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  change dist ((line a x t).weights i) ((line a x u).weights i) ≤ dist (t:ℝ) (u:ℝ)
  have h (v : Dm k) : v.weights i ≤ 1 :=
    (Finset.single_le_sum (f := v.weights) (fun j _ => v.nonneg j)
      (Finset.mem_univ i)).trans_eq v.total_of_fintype
  rw [Real.dist_eq,Real.dist_eq,line_coord,line_coord,show
      (1-(t:ℝ))*a.weights i + (t:ℝ)*x.weights i -
      ((1-(u:ℝ))*a.weights i + (u:ℝ)*x.weights i) =
      ((t:ℝ)-(u:ℝ))*(x.weights i - a.weights i) by ring,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have hx : (0:ℝ) ≤ x.weights i := x.nonneg i
  have ha : (0:ℝ) ≤ a.weights i := a.nonneg i
  exact abs_le.mpr ⟨by linarith [h a],by linarith [h x]⟩

def box (S : Set (Dm k)) : Set (Dm k) :=
  {x | ∀ i, ∃ a ∈ S, ∃ b ∈ S, a.weights i ≤ x.weights i ∧ x.weights i ≤ b.weights i}

theorem box_contains (S : Set (Dm k)) : S ⊆ box S :=
  fun x hx _ => ⟨x,hx,x,hx,le_rfl,le_rfl⟩

theorem box_mono {S T : Set (Dm k)} (h : S ⊆ T) : box S ⊆ box T := by
  intro x hx i
  obtain ⟨a,ha,b,hb,e⟩ := hx i
  exact ⟨a,h ha,b,h hb,e⟩

theorem box_diam {S : Set (Dm k)} (hr : 0 < r)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < r) :
    ∀ x ∈ box S, ∀ y ∈ box S, dist x y < r := by
  intro x hx y hy
  rw [dcoord]
  apply (dist_pi_lt_iff hr).mpr
  intro i
  obtain ⟨a,ha,b,hb,e,f⟩ := hx i
  obtain ⟨c,hc,d,hd,g,l⟩ := hy i
  have hc' (u) (hu : u ∈ S) (v) (hv : v ∈ S) : u.weights i - v.weights i < r := by
    have he := h u hu v hv
    rw [dcoord] at he
    have hh := (dist_pi_lt_iff hr).mp he i
    rw [Real.dist_eq] at hh
    exact (abs_lt.mp hh).2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hc' b hb c hc,hc' d hd a ha]

theorem box_line {S : Set (Dm k)} {a x : Dm k} (ha : a ∈ box S) (hx : x ∈ box S)
    (t : I) : line a x t ∈ box S := by
  intro i
  obtain ⟨p,hp,q,hq,e,f⟩ := ha i
  obtain ⟨u,hu,v,hv,g,l⟩ := hx i
  rw [line_coord]
  rcases le_total (a.weights i) (x.weights i) with h|h
  · refine ⟨p,hp,v,hv,?_,?_⟩ <;> nlinarith [t.property.1,t.property.2]
  · refine ⟨u,hu,q,hq,?_,?_⟩ <;> nlinarith [t.property.1,t.property.2]

theorem box_contract {S : Set (Dm k)} (h : S.Nonempty) : ContractibleSpace (box S) := by
  obtain ⟨a,ha⟩ := h
  let c : box S := ⟨a,box_contains S ha⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨c,⟨{
    toFun := fun p => ⟨line c.val p.2.val (unitInterval.symm p.1),
      box_line c.property p.2.property _⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · apply Continuous.subtype_mk
    exact line_cont c.val (fun p : I × box S => p.2.val) (fun p => unitInterval.symm p.1)
      (continuous_subtypeVal.comp continuous_snd) (unitInterval.continuous_symm.comp continuous_fst)
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

theorem dm_contract (a : Dm k) : ContractibleSpace (Dm k) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨a,⟨{
    toFun := fun p => line a p.2 (unitInterval.symm p.1)
    continuous_toFun := line_cont a (fun p : I × Dm k => p.2) (fun p => unitInterval.symm p.1)
      continuous_snd (unitInterval.continuous_symm.comp continuous_fst)
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp
  }⟩⟩

end
end VChain.Sing
#print axioms VChain.Sing.face_dist
#print axioms VChain.Sing.box_contract
