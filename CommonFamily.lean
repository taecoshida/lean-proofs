module
public import JointDeck
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint

variable {I J : Type} [Fintype I] [Fintype J]

theorem simultaneous [Nonempty I] (k : I → ℕ) (n : ℕ)
    (hk : ∀ i, 1 ≤ k i) (hn : budget (Fintype.card I) (∑ i, k i) ≤ n) :
    Realizes n (fun x : Words k => ProdC (orders k x)) := by
  have bound (x : Words k) (i : I) : 0 < orders k x i ∧ orders k x i < 2^(k i) := by
    unfold orders; have := (x i).isLt; omega
  exact realize (fun x i => (bound x i).1)
    (layout k n (orders k) hk bound hn) _ (fun _ => ⟨AddEquiv.refl _⟩)

theorem savings (k : I → ℕ) (hk : ∀ i, 1 ≤ k i) :
    budget (Fintype.card I) (∑ i, k i) ≤ cost (Fintype.card I) (∑ i, k i) := by
  have hh : Fintype.card I ≤ ∑ i, k i := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => hk i))
  unfold budget cost
  omega

/-- The stated bound, with all choices made on one common vertex set. -/
theorem quantitative [Nonempty I] (k : I → ℕ) (n : ℕ)
    (hk : ∀ i, 2 ≤ k i) (hn : cost (Fintype.card I) (∑ i, k i) ≤ n) :
    Realizes n (fun x : Words k => ProdC (orders k x)) := by
  have h (i) : 1 ≤ k i := le_trans (by decide) (hk i)
  exact simultaneous k n h ((savings k h).trans hn)

theorem finite_family (G : J → Type) [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, Realizes n G := by
  obtain ⟨K,fk,ne,l,d,hl,hd,e⟩ := rectangular G
  refine ⟨budget (Fintype.card K) (∑ _ : K, l),fun n hn => ?_⟩
  exact realize (fun j i => (hd j i).1)
    (layout (fun _ => l) n d (fun _ => by omega) hd hn) G e

theorem rational_family (G : J → Type)
    [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, ∃ (W T : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype T)
      (X : J → Complex W T), Fintype.card W = n ∧ 3 ≤ n ∧
      (∀ j, (X j).QTree) ∧
      (∀ j, Nonempty ((X j).H univ ≃+ G j)) ∧
      (∀ j (S : Finset W), S ≠ univ → Module.IsTorsionFree ℤ ((X j).H S)) ∧
      ∀ i j, Deck (X i) (X j) := by
  obtain ⟨N,h⟩ := finite_family G
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨W,T,fw,dw,ft,X,c,h₃,t,y,f,d⟩ := h n hn
  exact ⟨W,T,fw,dw,ft,X,c,h₃,fun j => (X j).rational (t j),y,f,d⟩

open OB.Profile
theorem on_deck {a b : ℕ} (pos : 0 < b) (large : 2*b+2 ≤ a) :
    ∃ (e : Bool → Bool → ℕ) (N : ℕ), (∀ n ≥ N, Realizes n (fun j => Family (e j))) ∧
    (∀ j, Fintype.card (Family (e j)) = 2^a) ∧
    (∀ h ≤ b, Fintype.card (K h (Family (e true))) =
      Fintype.card (K h (Family (e false)))) ∧
    ¬Nonempty (Family (e true) ≃+ Family (e false)) := by
  obtain ⟨l,r,_,_,sl,sr,h,ne⟩ := ambiguity pos large
  let e := fun j : Bool => if j then l else r
  obtain ⟨N,H⟩ := finite_family (fun j => Family (e j))
  refine ⟨e,N,H,?_,h,ne⟩
  intro j
  have a' : ∑ i, e j i = a := by cases j; exact sr; exact sl
  rw [Fintype.card_pi]
  simp only [ZMod.card,prod_pow_eq_pow_sum,a']

open OB.Hidden
theorem hidden {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (hn : 36*t^2 + 37*t + 1 ≤ n) :
    Fintype.card (Bits t) = 2^t ∧ Realizes n (fun x : Bits t => G x) ∧
    (∀ x : Bits t, Fintype.card (G x) = 2^(4*t^2)) ∧
    (∀ x : Bits t, ∀ h ≤ t, Fintype.card (K h (G x)) = 2^(2*t*h)) ∧
    ∀ x y : Bits t, Nonempty (G x ≃+ G y) → x = y := by
  refine ⟨manyBits t,?_,Hidden.order,fun x _ le => small x le,distinguish⟩
  let _ : NeZero t := ⟨by omega⟩
  let d : Bits t → Slot t → ℕ := fun x u => 2^e x u
  have hk (u : Slot t) : 1 ≤ length u := by unfold length; split <;> omega
  have hd (x : Bits t) (u : Slot t) : 0 < d x u ∧ d x u < 2^length u := by
    refine ⟨pow_pos (by decide) _,Nat.pow_lt_pow_right (by decide) ?_⟩
    unfold e length; split_ifs <;> omega

  have bound : Joint.budget (Fintype.card (Slot t)) (∑ u : Slot t, length u) ≤ n := by
    rw [used,show Fintype.card (Slot t) = 2*t by simp [Slot,mul_comm]]
    unfold Joint.budget
    omega
  exact realize (fun x u => (hd x u).1)
    (layout length n d hk hd bound) _ (fun _ => ⟨AddEquiv.refl _⟩)
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.simultaneous
#print axioms OB.Rim.Joint.quantitative
#print axioms OB.Rim.Joint.finite_family
#print axioms OB.Rim.Joint.rational_family
#print axioms OB.Rim.Joint.on_deck
#print axioms OB.Rim.Joint.hidden
