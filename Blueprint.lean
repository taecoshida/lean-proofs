module
public import Assembly
public import Switch
public import Readout
public import Masks
@[expose] public section

noncomputable section
namespace OB
open Finset
variable {I J P K T V : Type} [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]
  [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
/-- Local test suite. No homology, deck or group identification hypothesis.
The matrix is the boundary with selected columns replaced. -/
structure Local [Fintype V] [LinearOrder V] [DecidableEq V] (X : Complex V T) (d : I → ℕ) where
  root : V
  idx : T ≃ Star.Chord root
  stage : T → ℕ
  close : I ↪ T
  L : (T → ℤ) →ₗ[ℤ] Star.Z V
  tri : Pivot.Eliminable ((Pivot.reindex root idx).toLinearMap.comp L) stage
  unchanged : ∀ t, (∀ i, close i ≠ t) → L (Pivot.col t) = X.A (Pivot.col t)
  len : I → ℕ
  out : ∀ a i, Digit.Output (len i) (d i) (a i)
    ((Pivot.basis root idx L tri).symm (X.A (Rows.sectionMap close a)) (close i))
  paths : ∀ v i, Probe X v (close i)

def tests [Fintype V] [LinearOrder V] [DecidableEq V] {X : Complex V T} {d : I → ℕ}
    (h : Local X d) : Rows.Tests X d where
  E := Pivot.basis h.root h.idx h.L h.tri
  close := h.close
  untouched := h.unchanged
  lengths := h.len
  out := h.out
  paths := h.paths

/-- Order for edge orientation, canonical sum equality for the switch. -/
def Build (n : ℕ) (d : J → I → ℕ) :=
  ∃ (P K T : Type) (_ : Fintype P) (_ : Fintype K) (_ : Fintype T)
    (_ : DecidableEq P) (_ : DecidableEq K) (_ : DecidableEq T)
    (_ord : LinearOrder (Switch.Site P K))
    (g : Switch.Data P K) (base : Switch.Static P K) (bits : J → K → Bool)
    (X : J → Complex (Switch.Site P K) T),
    Fintype.card (Switch.Site P K) = n ∧ 3 ≤ n ∧
    (∀ j, Nonempty (Local (X j) (d j))) ∧
    ∀ j, (X j).num = Switch.count g base (bits j)

omit [Fintype J] in
theorem assemble {n : ℕ} {d : J → I → ℕ} (b : Build n d) : Layout n d := by
  obtain ⟨P,K,T,fp,fk,ft,dp,dk,dt,ord,g,base,bits,X,hn,h3,h,counts⟩ := b
  let F := fun j => tests (h j).some
  refine ⟨Switch.Site P K,T,inferInstance,inferInstance,ft,X,
    fun j => Rows.cut (F j),hn,h3,fun j => Rows.readable (F j),?_⟩
  intro i j
  exact Switch.matching g base (bits i) (bits j) (X i) (X j) (counts i) (counts j)

def seed (s : ℕ) : ℕ := Nat.find (show ∃ h, 16*s ≤ 2^h from
  ⟨16*s,Nat.lt_two_pow_self.le⟩)
def m (s : ℕ) := 2^seed s
theorem m_spec (s : ℕ) : 16*s ≤ m s ∧ ∀ h, 16*s ≤ 2^h → m s ≤ 2^h := by
  refine ⟨Nat.find_spec (p := fun j => 16*s ≤ 2^j) (show ∃ h, 16*s ≤ 2^h from ⟨16*s,Nat.lt_two_pow_self.le⟩),fun h hh => ?_⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show seed s ≤ h from Nat.find_min' _ hh)
theorem m_small {s : ℕ} (hs : 1 ≤ s) : m s < 32*s := by
  have lo := (m_spec s).1
  unfold m at *
  cases he : seed s with
  | zero => rw [he,pow_zero] at lo; omega
  | succ h =>
    have q : 2^h < 16*s := by
      by_contra! e
      have : seed s ≤ h := Nat.find_min' _ e
      omega
    rw [pow_succ]; omega

def cost (s B : ℕ) := 1 + s + 14*B + min (12*s*(s-1)) (6*m s)

def VGeometry := ∀ (J I : Type) [Fintype J] [Fintype I] [Nonempty I]
    (k : I → ℕ) (n : ℕ) (d : J → I → ℕ),
    (∀ i, 2 ≤ k i) → (∀ j i, 0 < d j i ∧ d j i < 2^(k i)) →
    cost (Fintype.card I) (∑ i, k i) ≤ n → Build n d

def UGeometry := ∀ (n k : ℕ), 4 ≤ k → 5*k+2 ≤ n →
    Build n (fun j : Fin (2^k - 1) => fun _ : Unit => j.val + 1)

abbrev Words (k : I → ℕ) := (i : I) → Fin (2^(k i) - 1)
def orders (k : I → ℕ) (x : Words k) (i : I) := (x i).val + 1

theorem C04 (hv : VGeometry) [Nonempty I] (k : I → ℕ) (n : ℕ)
    (hk : ∀ i, 2 ≤ k i) (hn : cost (Fintype.card I) (∑ i, k i) ≤ n) :
    Realizes n (fun x : Words k => ProdC (orders k x)) := by
  classical
  have bound (x : Words k) (i : I) : 0 < orders k x i ∧ orders k x i < 2^(k i) := by
    unfold orders; have := (x i).isLt; omega
  exact realize (fun x i => (bound x i).1)
    (assemble (hv _ _ k n (orders k) hk bound hn)) _ (fun _ => ⟨AddEquiv.refl _⟩)

theorem C05 (hv : VGeometry) (G : J → Type) [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, Realizes n G := by
  obtain ⟨K,fk,ne,k,d,hk,hd,e⟩ := rectangular G
  refine ⟨cost (Fintype.card K) (∑ _ : K, k),fun n hn => ?_⟩
  exact realize (fun j i => (hd j i).1)
    (assemble (hv J K (fun _ => k) n d (fun _ => hk) hd hn)) G e

theorem C03 (hu : UGeometry) (n : ℕ) (hn : 22 ≤ n) :
    Many n (2^((n-2)/5)-1) :=
  exponential_from_layout (fun n k hk h => assemble (hu n k hk h)) n hn
end OB
