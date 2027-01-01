module
public import Geometry
public import Threshold
public import Rational
public import Converse
@[expose] public section

noncomputable section
namespace OB
open Finset
/-- V alone implies a weaker exponential bound without the short U plan. -/
theorem exponentialV (v : VPlan) (n : ℕ) (hn : 30 ≤ n) :
    Many n (2^((n-2)/14)-1) := by
  let k := (n-2)/14
  let d := fun j : Fin (2^k-1) => fun _ : Unit => j.val+1
  let G := fun i : Fin (2^k-1) => ZMod (i.val+1)
  have h : cost (Fintype.card Unit) (∑ _ : Unit, k) ≤ n := by
    simp [cost]; unfold k; omega
  have hd (j : Fin (2^k-1)) (i : Unit) : 0 < d j i ∧ d j i < 2^k := by
    have := j.isLt; unfold d; omega
  have b := v _ _ (fun _ : Unit => k) n d (fun _ => by unfold k; omega) hd h
  refine ⟨G,inferInstance,realize (fun j i => (hd j i).1) (assemble (from_construction b)) G
    (fun i => ⟨AddEquiv.piUnique (fun _ : Unit => G i)⟩),?_⟩
  rintro i j ⟨e⟩
  have hc : Fintype.card (ZMod (i.val+1)) = Fintype.card (ZMod (j.val+1)) :=
    Fintype.card_congr e.toEquiv
  rw [ZMod.card,ZMod.card] at hc
  exact Fin.ext (Nat.succ.inj hc)

namespace Profile
def Collision (a b : ℕ) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
    (e : I → ℕ) (f : J → ℕ),
    (∀ i, 0 < e i) ∧ (∀ j, 0 < f j) ∧ (∑ i, e i) = a ∧ (∑ j, f j) = a ∧
    (∀ h ≤ b, Fintype.card (K h (Family e)) = Fintype.card (K h (Family f))) ∧
    ¬Nonempty (Family e ≃+ Family f)

theorem threshold {a b : ℕ} (pos : 0 < b) : Collision a b ↔ 2*b+2 ≤ a := by
  constructor
  · rintro ⟨I,J,fi,fj,di,dj,e,f,pe,pf,se,sf,h,ne⟩
    exact le_of_not_gt (fun lt => ne (unique_below pe pf se sf lt h))
  · intro large
    obtain ⟨e,f,p⟩ := ambiguity pos large
    exact ⟨Bool,Bool,inferInstance,inferInstance,inferInstance,inferInstance,e,f,p⟩

theorem on_deck (v : VPlan) {a b : ℕ} (pos : 0 < b) (large : 2*b+2 ≤ a) :
    ∃ (e : Bool → Bool → ℕ) (N : ℕ), (∀ n ≥ N, Realizes n (fun j => Family (e j))) ∧
    (∀ j, Fintype.card (Family (e j)) = 2^a) ∧
    (∀ h ≤ b, Fintype.card (K h (Family (e true))) =
      Fintype.card (K h (Family (e false)))) ∧
    ¬Nonempty (Family (e true) ≃+ Family (e false)) := by
  obtain ⟨l,r,_,_,sl,sr,h,ne⟩ := ambiguity pos large
  let e := fun j : Bool => if j then l else r
  obtain ⟨N,H⟩ := V v (fun j => Family (e j))
  refine ⟨e,N,H,?_,h,ne⟩
  intro j
  have a' : ∑ i, e j i = a := by cases j; exact sr; exact sl
  rw [Fintype.card_pi]
  simp only [Z,ZMod.card,prod_pow_eq_pow_sum,a']
end Profile

theorem rational_family {J : Type} (v : VPlan) [Fintype J] (G : J → Type)
    [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, ∃ (W T : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype T)
      (X : J → Complex W T), Fintype.card W = n ∧ 3 ≤ n ∧
      (∀ j, (X j).QTree) ∧
      (∀ j, Nonempty ((X j).H univ ≃+ G j)) ∧
      (∀ j (S : Finset W), S ≠ univ → Module.IsTorsionFree ℤ ((X j).H S)) ∧
      ∀ i j, Deck (X i) (X j) := by
  obtain ⟨N,h⟩ := V v G
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨W,T,fw,dw,ft,X,c,h₃,t,y,f,d⟩ := h n hn
  exact ⟨W,T,fw,dw,ft,X,c,h₃,fun j => (X j).rational (t j),y,f,d⟩
end OB
