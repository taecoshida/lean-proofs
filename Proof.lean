module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import PowerLimit

@[expose] public section
open Finset Filter Topology
open scoped Classical
namespace PaperData
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

/-- The sign `(-1) ^ i`, where `i` is the number of elements of `G` smaller than `v`. -/
def incidence (v : V) (G : Finset V) : ℤ := (-1) ^ (G.filter (· < v)).card

/-- The simplicial boundary. The coefficient of `∂ f` at `G` is the signed sum of the coefficients
of `f` at the sets `G ∪ {v}` with `v ∉ G`. -/
def boundary : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun f G := ∑ v ∈ Gᶜ, incidence v G * f (insert v G)
  map_add' f g := by ext G; simp [mul_add, sum_add_distrib]
  map_smul' c f := by ext G; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun _ _ => by ring

/-- Chains supported on the members of `T` with `k` vertices. -/
def chains (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) where
  carrier := {f | ∀ G, f G ≠ 0 → G ∈ T ∧ G.card = k}
  zero_mem' := fun G h => absurd rfl h
  add_mem' := fun {f g} hf hg G h => by
    by_cases h0 : f G = 0
    · exact hg G (by simpa [h0] using h)
    · exact hf G h0
  smul_mem' := fun c f hf G h => hf G fun h0 => h (by simp [h0])

/-- Cycles supported on the members of `T` with `k` vertices. -/
def cycles (T : Set (Finset V)) (k : ℕ) : Submodule ℤ (Finset V → ℤ) :=
  chains T k ⊓ LinearMap.ker boundary

/-- The reduced homology of `T` in degree `k - 1`: cycles on faces with `k` vertices, modulo
boundaries of chains on faces with `k + 1` vertices. -/
abbrev Homology (T : Set (Finset V)) (k : ℕ) : Type _ :=
  cycles T k ⧸ ((chains T (k + 1)).map boundary).comap (cycles T k).subtype
def IsComplex (T : Set (Finset V)) : Prop := ∀ G ∈ T, ∀ G', G' ⊆ G → G' ∈ T
def qBoundary (f : Finset V → ℚ) (G : Finset V) : ℚ :=
  ∑ v ∈ Gᶜ, (incidence v G : ℚ) * f (insert v G)

def SupportedQ (T : Set (Finset V)) (k : ℕ) (f : Finset V → ℚ) : Prop :=
  ∀ G, f G ≠ 0 → G ∈ T ∧ G.card = k

def RationalAcyclic (T : Set (Finset V)) : Prop :=
  ∀ k (f : Finset V → ℚ), SupportedQ T k f → qBoundary f = 0 →
    ∃ y, SupportedQ T (k+1) y ∧ qBoundary y = f
def logSize (G : Type) := Real.log (Nat.card G) / Real.log 2
abbrev Torsion (T : Set (Finset V)) (d : ℕ) := ↥(Submodule.torsion ℤ (Homology T d))
def onVertices {n : ℕ} (d : ℕ) (T : Set (Finset (Fin n))) :=
  IsComplex T ∧ (∀ v, {v} ∈ T) ∧ (∀ F ∈ T, F.card ≤ d+1) ∧ (∃ F ∈ T, F.card = d+1)

def admits (d : ℕ) (G : Type) [AddCommGroup G] (n : ℕ) :=
  ∃ T : Set (Finset (Fin n)), onVertices d T ∧ Nonempty (Torsion T d ≃+ G)

def treeAt (d : ℕ) (G : Type) [AddCommGroup G] (n : ℕ) :=
  ∃ T : Set (Finset (Fin n)), onVertices d T ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
    RationalAcyclic T ∧ Nonempty (Homology T d ≃+ G)

def ordinary (d : ℕ) (G : Type) [AddCommGroup G] := sInf {n | admits d G n}
def tree (d : ℕ) (G : Type) [AddCommGroup G] := sInf {n | treeAt d G n}
def cost (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  if q then tree d G else ordinary d G
def maximumOrder (d n : ℕ) : ℕ :=
  sSup (Set.range (fun T : Set (Finset (Fin n)) => Nat.card (Torsion T d)))
open Real
def maxLog (d n : ℕ) := log (maximumOrder d n) / log 2
def density (d n : ℕ) := maxLog d n / ((n-1).choose d)
def ratios (d : ℕ) := density d '' Set.Ici (d+1)
def mu (d : ℕ) := sSup (ratios d)
abbrev PowG (G : Type) (r : ℕ) := Fin r → G
def vertices (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  cost q d (PowG G r)
def rate (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  r * logSize G / (((vertices q d G r - 1).choose d) : ℝ)
def rates (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  rate q d G '' Set.Ici 1
def gamma (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] :=
  sSup (rates q d G)
end
end PaperData
open PaperData

theorem PowerTest.direct (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool) {d : ℕ} (hd : 2 ≤ d) :
    0 < gamma q d G ∧ gamma q d G ≤ mu d ∧
      Tendsto (fun r : ℕ => (cost q d (Fin r → G) : ℝ) / (r * logSize G)^((d:ℝ)⁻¹))
        atTop (𝓝 (((d.factorial:ℝ)/gamma q d G)^((d:ℝ)⁻¹))) := PowerPack.packing_limits_b G q hd
#print axioms PowerTest.direct
