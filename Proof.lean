module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import CompleteFamily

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
def topFaces (d : ℕ) (T : Set (Finset V)) := {F ∈ T | F.card = d + 1}
def RealizesTree {V : Type} [LinearOrder V] [Fintype V] (d : ℕ) (T : Set (Finset V))
    (G : Type) [AddCommGroup G] : Prop :=
  IsComplex T ∧ (∀ v, {v} ∈ T) ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
  (∀ F ∈ T, F.card ≤ d+1) ∧ (∃ F ∈ T, F.card = d+1) ∧
  (topFaces d T).ncard = (Fintype.card V - 1).choose d ∧ RationalAcyclic T ∧
  Nonempty (Homology T d ≃+ G) ∧ ∀ j, j ≠ d → Subsingleton (Homology T j)
def tops (d : ℕ) (X : Set (Finset V)) := univ.filter (fun F => F ∈ X ∧ F.card = d+1)
open Module
section
variable (p : ℕ)
abbrev multiples (A : Type) [AddCommGroup A] := (LinearMap.lsmul ℤ A (p:ℤ)).range
variable [Fact p.Prime]
def dim (A : Type) [AddCommGroup A] := finrank (ZMod p) (ModN A p)
def width (A : Type) [AddCommGroup A] (a : ℕ) := dim p ↥(multiples (p^a) A)
end
def profile (G : Type) [AddCommGroup G] (q : Nat.Primes) (b : ℕ) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  width q.val G b
def w (m : ℕ) := m + 20
def threshold (m : ℕ) := 32 * w m ^ 2 + 4
def price (m : ℕ) := 10000 * (w m:ℝ)^4 * 4^(w m)
def steps (m : ℕ) := 100 * ((m:ℝ)+1)
def constant (m : ℕ) := min (1 / (2:ℝ)^threshold m) (1 / (price m * steps m))
def budget {I : Type} [Fintype I] (G : I → Type) (k : ℕ) :=
  1 + (k:ℝ) + ∑ i, logSize (G i)
abbrev Faces (n : ℕ) := Set (Finset (Fin n))
variable {I : Type} (T : Type) [AddCommGroup T] [Finite T]
  (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

def compatible (k : ℕ) : Prop :=
  ∀ i p t, profile T p t ≤ profile (G i) p t ∧ profile (G i) p t ≤ profile T p t + k
def prescribed (d k n : ℕ) :=
  ∃ Z : I → Faces n, (∀ i, RealizesTree d (Z i) (G i)) ∧
  (∀ i, (tops d (⋂ j, Z j)).card + k = (tops d (Z i)).card) ∧
  Nonempty (Homology (⋂ j, Z j) d ≃+ ((Fin k → ℤ) × T))
end
end PaperData
open PaperData

theorem ExchangeTest.criterion {I : Type} [Fintype I] [Nontrivial I] {n d k : ℕ}
    (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]
    (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hb : budget G k ≤ PaperData.constant (Fintype.card I) * (n-2).choose d) :
    prescribed T G d k n ↔ compatible T G k := SingleSlot.Complete.fixed_criterion T G hd hn hb
#print axioms ExchangeTest.criterion
