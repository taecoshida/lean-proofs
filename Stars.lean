module

public import CountingResult
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
The concrete barycentric space is covered by open vertex stars.
Its nerve is the original complex. Every nonempty intersection of a
nonempty family contracts to its barycentre inside the intersection.
-/
namespace VertexCounting
noncomputable section
open Finset
open scoped unitInterval

variable {n : ℕ}
def meetSets {Y : Type} (U : Fin n → Set Y) (s : Finset (Fin n)) : Set Y :=
  {x | ∀ i ∈ s, x ∈ U i}

def coverNerve {Y : Type} (U : Fin n → Set Y) : Set (Finset (Fin n)) :=
  {s | (meetSets U s).Nonempty}

def IsGoodCover {Y : Type} [TopologicalSpace Y] (U : Fin n → Set Y) : Prop :=
  (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
  (∀ s : Finset (Fin n), s.Nonempty → (meetSets U s).Nonempty → ContractibleSpace (meetSets U s))

def stars (X : OnVertices n) (i : Fin n) : Set (points X) := {x | 0 < x.val i}

theorem star_open (X : OnVertices n) (i : Fin n) : IsOpen (stars X i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtypeVal)

theorem stars_cover (X : OnVertices n) (x : points X) : ∃ i, x ∈ stars X i := by
  by_contra! h
  have zero : ∀ i, x.val i = 0 := fun i =>
    le_antisymm (not_lt.mp (h i)) (x.property.1 i)
  have e := x.property.2.1
  simp [zero] at e

theorem face_of_meet {X : OnVertices n} {s : Finset (Fin n)}
    (h : (meetSets (stars X) s).Nonempty) : s ∈ X.val := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨F,hF,h0⟩ := x.property.2.2
  apply X.property.1 F hF
  intro i hi
  by_contra hn
  exact (show 0 < x.val i from hx i hi).ne' (h0 i hn)

def bary (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then (s.card : ℝ)⁻¹ else 0

theorem bary_mem {X : OnVertices n} {s : Finset (Fin n)} (hs : s.Nonempty)
    (hF : s ∈ X.val) : bary s ∈ points X := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  refine ⟨fun i => ?_, ?_, s, hF, fun i hi => by simp [bary,hi]⟩
  · unfold bary
    split <;> positivity
  · simp [bary, hc.ne']

theorem bary_pos {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) : 0 < bary s i := by
  have hc := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  simp only [bary, hi, ↓reduceIte]
  positivity

theorem nerve_eq (hn : 1 ≤ n) (X : OnVertices n) : coverNerve (stars X) = X.val := by
  ext s
  constructor
  · exact face_of_meet
  · intro hs
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      let i : Fin n := ⟨0,hn⟩
      exact ⟨⟨bary {i}, bary_mem (singleton_nonempty i) (X.property.2 i)⟩,
        fun j hj => by simp at hj⟩
    · exact ⟨⟨bary s,bary_mem h hs⟩,fun _ h' => bary_pos h'⟩

def mix {X : OnVertices n} {s : Finset (Fin n)} (t : I)
    (x : meetSets (stars X) s) (i : Fin n) : ℝ :=
  (1-(t:ℝ))*x.val.val i + (t:ℝ)*bary s i

theorem mix_mem {X : OnVertices n} {s : Finset (Fin n)} (hs : s.Nonempty)
    (t : I) (x : meetSets (stars X) s) : mix t x ∈ points X := by
  have hb := bary_mem (X := X) hs (face_of_meet ⟨x.val,x.property⟩)
  have hx := x.val.property
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  refine ⟨fun i => add_nonneg (mul_nonneg h₁ (hx.1 i)) (mul_nonneg h₀ (hb.1 i)),?_,?_⟩
  · simp only [mix, sum_add_distrib, ← mul_sum, hx.2.1, hb.2.1]
    ring
  · obtain ⟨F,hF,hout⟩ := hx.2.2
    refine ⟨F,hF,fun i hi => ?_⟩
    have h : i ∉ s := fun his =>
      (show 0 < x.val.val i from x.property i his).ne' (hout i hi)
    simp [mix, hout i hi, bary, h]

theorem mix_pos {X : OnVertices n} {s : Finset (Fin n)}
    (t : I) (x : meetSets (stars X) s) (i : Fin n) (hi : i ∈ s) : 0 < mix t x i := by
  have h : 0 < x.val.val i := x.property i hi
  have h₁ := sub_nonneg.mpr t.property.2
  unfold mix
  rcases t.property.1.eq_or_lt with ht|ht
  · simpa [← ht] using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ h.le) (mul_pos ht (bary_pos hi))

theorem contract_star {X : OnVertices n} {s : Finset (Fin n)} (hs : s.Nonempty)
    (h : (meetSets (stars X) s).Nonempty) : ContractibleSpace (meetSets (stars X) s) := by
  let center : meetSets (stars X) s :=
    ⟨⟨bary s,bary_mem hs (face_of_meet h)⟩,fun _ hi => bary_pos hi⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center, ⟨{
    toFun := fun p => ⟨⟨mix p.1 p.2, mix_mem hs _ _⟩, mix_pos _ _⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    unfold mix
    have ht : Continuous (fun p : I × ↥(meetSets (stars X) s) => (p.1:ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    have hx : Continuous (fun p : I × ↥(meetSets (stars X) s) => p.2.val.val i) :=
      (continuous_apply i).comp
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp [mix]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp [mix,center]

theorem good_stars (X : OnVertices n) : IsGoodCover (stars X) :=
  ⟨star_open X,stars_cover X,fun _ hs h => contract_star hs h⟩

end
end VertexCounting
#print axioms VertexCounting.nerve_eq
#print axioms VertexCounting.good_stars
