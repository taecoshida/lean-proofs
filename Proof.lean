module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Continuous
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.ContinuousMap.Compact
public import KWComplete

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace PalomarKW
universe u
variable {E : Type u} {n : ℕ}
abbrev Law (E : Type u) := (E → ℝ) → ℝ
def valid (a : Fin n → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1
abbrev Row (E : Type u) (n : ℕ) :=
  {p : (Fin n → E) × (Fin n → ℝ) // valid p.2}
def pos (r : Row E n) := r.val.1
def wt (r : Row E n) := r.val.2
def law (r : Row E n) : Law E := fun g => ∑ i, wt r i * g (pos r i)
def mass (μ : Law E) (A : Set E) := μ (fun x => if x ∈ A then 1 else 0)
def atom (μ : Law E) (x : E) := mass μ {x}
def cap (n : ℕ) (μ : Law E) := ∃ r : Row E n, law r = μ
def supports (μ : Law E) (A : Set E) := ∀ x, 0 < atom μ x → x ∈ A
open Filter
structure Geo (E : Type u) where
  d : E → E → ℝ
  self : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  sep : ∀ x y, x ≠ y → 0 < d x y
namespace Geo
variable (D : Geo E)
def side (μ ν : Law E) (e : ℝ) : Prop :=
  ∀ A B : Set E, (∀ x ∈ A, ∀ y, D.d x y < e → y ∈ B) → mass μ A ≤ mass ν B + e
def near (μ ν : Law E) (e : ℝ) := D.side μ ν e ∧ D.side ν μ e
variable {D} {μ ν τ : Law E} {e f : ℝ}
theorem near.mono (h : D.near μ ν e) (hef : e ≤ f) : D.near μ ν f := by
  have H : ∀ a b, D.side a b e → D.side a b f := by
    intro a b hab A B ha
    have := hab A B fun x hx y hy => ha x hx y (hy.trans_le hef)
    linarith
  exact ⟨H _ _ h.1,H _ _ h.2⟩
variable (D)
def atPoint (f : ℕ → E) (x : E) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, D.d (f j) x < e
end Geo
def lim (u : ℕ → ℝ) (b : ℝ) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, |u j - b| < e
namespace Geo
variable (D : Geo E)
def listLimit (R : ℕ → Row E n) (r : Row E n) :=
  (∀ i, lim (fun j => wt (R j) i) (wt r i)) ∧
  (∀ i, D.atPoint (fun j => pos (R j) i) (pos r i))
def qOpen (D : Geo E) (V : Set (Law E)) : Prop :=
  ∀ (m : ℕ) (r : Row E m) (R : ℕ → Row E m),
    D.listLimit R r → law r ∈ V → ∀ᶠ j in atTop, law (R j) ∈ V
end Geo
universe v
variable {B : Type v}
def finiteLaw (μ : Law E) := ∃ n, cap n μ
namespace Geo
variable (D : Geo E)

@[instance_reducible] def quotientTop : TopologicalSpace (Law E) where
  IsOpen := D.qOpen
  isOpen_univ := fun _ _ _ _ _ => Eventually.of_forall fun _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht n r R h hr =>
    (hs n r R h hr.1).and (ht n r R h hr.2)
  isOpen_sUnion := by
    intro S hS n r R h hr
    obtain ⟨V,hV,hrV⟩ := Set.mem_sUnion.mp hr
    filter_upwards [hS V hV n r R h hrV] with j hj
    exact Set.mem_sUnion.mpr ⟨V,hV,hj⟩

def lpOpen (V : Set (Law E)) : Prop :=
  ∀ μ, finiteLaw μ → μ ∈ V → ∃ e : ℝ, 0 < e ∧
    ∀ ν, finiteLaw ν → D.near ν μ e → ν ∈ V

@[instance_reducible] def lpTop : TopologicalSpace (Law E) where
  IsOpen := D.lpOpen
  isOpen_univ := fun _ _ _ => ⟨1,one_pos,fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht μ hμ hm
    obtain ⟨e,he,H⟩ := hs μ hμ hm.1
    obtain ⟨f,hf,K⟩ := ht μ hμ hm.2
    exact ⟨min e f,lt_min he hf,fun ν hv h =>
      ⟨H ν hv (h.mono (min_le_left _ _)), K ν hv (h.mono (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS μ hf h
    obtain ⟨V,hV,hrV⟩ := Set.mem_sUnion.mp h
    obtain ⟨e,he,H⟩ := hS V hV μ hf hrV
    exact ⟨e,he,fun ν hv hν => Set.mem_sUnion.mpr ⟨V,hV,H ν hv hν⟩⟩
end Geo

variable [TopologicalSpace B]
def solves (T : TopologicalSpace (Law E)) (n : ℕ) (A : B → Set E) :=
  ∃ f : B → Law E, @Continuous B (Law E) _ T f ∧
    ∀ b, cap n (f b) ∧ supports (f b) (A b)
def least (P : ℕ → Prop) : Option ℕ :=
  if h : ∃ k, P k then some (Nat.find h) else none
def cost (T : TopologicalSpace (Law E)) (A : B → Set E) :=
  least fun k => solves T (k+1) A
def secat (T : TopologicalSpace (Law E)) (p : E → B) :=
  cost T fun b => {x | p x = b}
def metric (E : Type u) [MetricSpace E] : Geo E where
  d := dist
  self := dist_self
  sym := dist_comm
  tri := dist_triangle
  sep := fun _ _ h => dist_pos.mpr h
abbrev I := Set.Icc (0:ℝ) 1
def t0 : I := ⟨0,le_rfl,zero_le_one⟩
def t1 : I := ⟨1,zero_le_one,le_rfl⟩
def time {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : I :=
  ⟨(i.val:ℝ) / ((r-1:ℕ):ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (show 1 < r from hr)))).mpr
      (Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.isLt))⟩

variable {X : Type u} [TopologicalSpace X]
abbrev Paths (X : Type u) [TopologicalSpace X] := C(I,X)
def based (x : X) : Set (Paths X) := {γ | γ t0 = x}
def readPoints (X : Type u) [TopologicalSpace X] {r : ℕ} (hr : 2 ≤ r) :
    Paths X → Fin r → X := fun γ i => γ (time hr i)
section
variable {Y : Type u} [MetricSpace Y]
def acat (x : Y) : Option ℕ :=
  secat (metric (↥(based x))).quotientTop (fun γ : ↥(based x) => γ.val t1)
def dcat (x : Y) : Option ℕ :=
  cost (metric (Paths Y)).lpTop (fun b : Y => {γ : Paths Y | γ t0 = b ∧ γ t1 = x})
end
def ATC (X : Type u) [MetricSpace X] {r : ℕ} (hr : 2 ≤ r) : Option ℕ :=
  secat (metric (Paths X)).quotientTop (readPoints X hr)
def dTC (X : Type u) [MetricSpace X] {r : ℕ} (hr : 2 ≤ r) : Option ℕ :=
  secat (metric (Paths X)).lpTop (readPoints X hr)
end PalomarKW
open PalomarKW

theorem PalomarKW.comparePaths : ∀ (X : Type u) [MetricSpace X], (∀ x : X, acat x = dcat x) ∧ (∀ r : ℕ, ∀ hr : 2 ≤ r, ATC X hr = dTC X hr) := fun X _ => KW.knudsen_weinberger X
#print axioms PalomarKW.comparePaths
