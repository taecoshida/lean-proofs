module

public import Uniform
public import Simplices
public import Stars

@[expose] public section

/-!
A finite polyhedron carries arbitrarily fine tuple chains. A tuple inside
one open star determines a subcomplex made of the closed faces spanned by
the individual supports, together with their subfaces. This subcomplex is
a cone. It never adds a vertex outside a common ambient closed simplex.
-/
namespace VertexCounting
open VChain VChain.Frame Finset
open scoped unitInterval
noncomputable section
variable {n : ℕ} {X : OnVertices n} {r : ℝ}

theorem compact_points (X : OnVertices n) : CompactSpace (points X) := by
  let S (F : Finset (Fin n)) := {x : Fin n → ℝ | ∀ i, i ∉ F → x i = 0}
  have hS (F : Finset (Fin n)) : IsClosed (S F) := by
    have e : S F = ⋂ i, ⋂ (_ : i ∉ F), {x : Fin n → ℝ | x i = 0} := by
      ext x
      simp [S]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have closed : IsClosed (points X) := by
    have ex : points X = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩
        ({x : Fin n → ℝ | ∑ i, x i = 1} ∩ ⋃ F ∈ X.val, S F) := by
      ext x
      simp [points,S]
    rw [ex]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
        (X.val.toFinite.isClosed_biUnion fun F _ => hS F))
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ))).of_isClosed_subset closed
  intro x hx
  exact ⟨hx.1,fun i => (single_le_sum (f := x) (fun j _ => hx.1 j)
    (mem_univ i)).trans_eq hx.2.1⟩

def supp (x : points X) := univ.filter fun i => 0 < x.val i

theorem mem_supp (x : points X) (i : Fin n) : i ∈ supp x ↔ 0 < x.val i := by
  simp [supp]

theorem supp_face (x : points X) : supp x ∈ X.val :=
  face_of_meet ⟨x,fun i hi => (mem_supp x i).mp hi⟩

theorem supp_zero (x : points X) {i : Fin n} (hi : i ∉ supp x) : x.val i = 0 :=
  le_antisymm (not_lt.mp (mt (mem_supp x i).mpr hi)) (x.property.1 i)

theorem coord_le (x : points X) (i : Fin n) : x.val i ≤ 1 :=
  (single_le_sum (f := x.val) (fun j _ => x.property.1 j) (mem_univ i)).trans_eq x.property.2.1

def region (X : OnVertices n) (K : Set (Finset (Fin n))) : Set (points X) :=
  {x | supp x ∈ K}

def principal (F : Finset (Fin n)) : Set (Finset (Fin n)) := {G | G ⊆ F}

def hull (X : OnVertices n) (l : List (points X)) : Set (Finset (Fin n)) :=
  {F | F = ∅ ∨ ∃ x ∈ l, F ⊆ supp x}

theorem hull_down (l : List (points X)) : (simplex (Fin n)).Down (hull X l) := by
  intro i j hi hj
  change (j : Finset (Fin n)) ⊆ i at hj
  rcases hi with h|⟨x,hx,e⟩
  · exact .inl (subset_empty.mp (h ▸ hj))
  · exact .inr ⟨x,hx,hj.trans e⟩

theorem hull_mono {l m : List (points X)} (h : m ⊆ l) : hull X m ⊆ hull X l := by
  rintro F (e|⟨x,hx,e⟩)
  · exact .inl e
  · exact .inr ⟨x,h hx,e⟩

theorem hull_le (h0 : (∅ : Finset (Fin n)) ∈ X.val) (l : List (points X)) :
    hull X l ⊆ X.val := by
  rintro F (rfl|⟨x,_,e⟩)
  · exact h0
  · exact X.property.1 _ (supp_face x) F e

def GoodScale (X : OnVertices n) (r : ℝ) : Prop :=
  0 < r ∧ ∀ l ∈ fine (Set.univ : Set (points X)) r, l.length ≠ 0 →
    ∃ v, ∀ F ∈ hull X l, insert v F ∈ hull X l

theorem GoodScale.smaller (h : GoodScale X r) {s : ℝ} (hs : 0 < s) (e : s ≤ r) :
    GoodScale X s :=
  ⟨hs,fun l hl => h.2 l (fine_sub Set.Subset.rfl e hl)⟩

theorem good_scale (X : OnVertices n) : ∃ r, GoodScale X r := by
  let _ := compact_points X
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ (star_open X)
    (fun x _ => Set.mem_iUnion.mpr (stars_cover X x))
  refine ⟨r,hr,?_⟩
  intro l hl hn
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (fun e => hn (congrArg List.length e))
  obtain ⟨i,hi⟩ := h x trivial
  have hs (y : points X) (hy : y ∈ l) : i ∈ supp y :=
    (mem_supp y i).mpr (hi (Metric.mem_ball.mpr (hl.2 y hy x hx)))
  refine ⟨i,?_⟩
  rintro F (rfl|⟨y,hy,e⟩)
  · exact .inr ⟨x,hx,insert_subset (hs x hx) (empty_subset _)⟩
  · exact .inr ⟨y,hy,insert_subset (hs y hy) e⟩

section Cone
variable {K : Set (Finset (Fin n))}

def blend (a x : points X) (t : I) (i : Fin n) :=
  (1-(t:ℝ))*a.val i + (t:ℝ)*x.val i

theorem blend_mem (a x : points X) (t : I) (h : supp a ∪ supp x ∈ X.val) :
    blend a x t ∈ points X := by
  refine ⟨fun i => add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) (a.property.1 i))
    (mul_nonneg t.property.1 (x.property.1 i)),?_,_,h,?_⟩
  · simp only [blend,sum_add_distrib,← mul_sum,a.property.2.1,x.property.2.1]
    ring
  · intro i hi
    rw [mem_union,not_or] at hi
    simp [blend,supp_zero a hi.1,supp_zero x hi.2]

theorem region_fills (hr : 0 < r) (hk : K ⊆ X.val) (hd : (simplex (Fin n)).Down K)
    (he : ∅ ∈ K) (v : Fin n) (hv : ∀ F ∈ K, insert v F ∈ K) :
    (tuples (points X)).Fills (fine (region X K) r) := by
  classical
  let a : points X := ⟨bary {v},bary_mem (singleton_nonempty v) (X.property.2 v)⟩
  have sa : supp a = {v} := by
    ext i
    rw [mem_supp]
    change 0 < bary {v} i ↔ _
    by_cases h : i = v <;> simp [h,bary]
  have ha : a ∈ region X K := by
    change supp a ∈ K
    rw [sa]
    exact hv ∅ he
  have hm (x : points X) (hx : x ∈ region X K) : supp a ∪ supp x ∈ K := by
    rw [sa,singleton_union]
    exact hv _ hx
  let J (t : I) (x : points X) : points X := if h : x ∈ region X K then
    ⟨blend a x t,blend_mem a x t (hk (hm x h))⟩ else if t = 0 then a else x
  have je (t : I) (x : points X) (hx : x ∈ region X K) :
      (J t x).val = blend a x t := by simp [J,hx]
  apply contract_fine hr a ha J
  · ext x i
    by_cases h : x ∈ region X K <;> simp [J,h,blend]
  · ext x i
    by_cases h : x ∈ region X K <;> simp [J,h,blend]
  · intro t x hx
    apply hd (hm x hx)
    change supp (J t x) ⊆ supp a ∪ supp x
    intro i hi
    by_contra hn
    rw [mem_union,not_or] at hn
    have h := (mem_supp _ _).mp hi
    rw [je t x hx] at h
    simp [blend,supp_zero a hn.1,supp_zero x hn.2] at h
  · intro t x hx y hy
    change dist (J t x).val (J t y).val ≤ dist x.val y.val
    rw [je t x hx,je t y hy]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    apply le_trans _ (dist_le_pi_dist x.val y.val i)
    simp only [Real.dist_eq,blend,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
  · intro x hx t u
    change dist (J t x).val (J u x).val ≤ dist (t:ℝ) (u:ℝ)
    rw [je t x hx,je u x hx]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [Real.dist_eq,Real.dist_eq,show blend a x t i - blend a x u i =
      ((t:ℝ)-(u:ℝ))*(x.val i - a.val i) by unfold blend; ring,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [x.property.1 i,coord_le a i],
      by linarith [a.property.1 i,coord_le x i]⟩

end Cone
end
end VertexCounting
#print axioms VertexCounting.good_scale
#print axioms VertexCounting.region_fills
