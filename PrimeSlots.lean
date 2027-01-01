module
public import OptimalRemoval
public import Mathlib.Data.ZMod.QuotientRing
@[expose] public section


/-! Arrange a family of prime powers into cyclic factors sharing
a prime, by giving each prime's occurrences distinct slots. -/
open Finset
namespace Layers
noncomputable section
variable {I : Type} [Fintype I]

theorem slots (p : I → ℕ) (hp : ∀ i, (p i).Prime) :
    ∃ (r q : ℕ) (f : I → Fin r), q.Prime ∧
      (∀ i j, p i = p j → f i = f j → i = j) ∧
      ∀ k, ∃ i, f i = k ∧ p i = q := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨0,2,isEmptyElim,Nat.prime_two,fun i => isEmptyElim i,fun k => Fin.elim0 k⟩
  | inr he =>
    let F := fun q => {i // p i = q}
    let cnt := fun i => Fintype.card (F (p i))
    obtain ⟨j,_,h⟩ := exists_max_image univ cnt univ_nonempty
    have hs : ∀ q, Fintype.card (F q) ≤ cnt j := by
      intro q
      by_cases hq : ∃ i, p i = q
      · obtain ⟨i,rfl⟩ := hq
        exact h i (mem_univ _)
      have : IsEmpty (F q) := ⟨fun i => hq ⟨i,i.property⟩⟩
      exact (Fintype.card_eq_zero.trans_le (Nat.zero_le _))
    let e := fun q => (Fintype.equivFin (F q)).toEmbedding.trans (Fin.castLEEmb (hs q))
    let f := fun i => e (p i) ⟨i,rfl⟩
    have hi (q) (i : F q) : f i.val = e q i := by
      obtain ⟨i,hi⟩ := i
      subst q
      rfl
    refine ⟨cnt j,p j,f,hp j,?_,?_⟩
    · intro i k heq he'
      have h1 := hi (p k) ⟨i,heq⟩
      have h2 := hi (p k) ⟨k,rfl⟩
      exact congrArg Subtype.val ((e (p k)).injective (h1.symm.trans (he'.trans h2)))
    · have hb : Function.Bijective (e (p j)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨(e _).injective,by rw [Fintype.card_fin]⟩
      intro k
      obtain ⟨i,hi'⟩ := hb.2 k
      exact ⟨i.val,(hi _ i).trans hi',i.property⟩

omit [Fintype I] in
theorem regroup {K : Type} (f : I → K) (A : I → Type) [∀ i, AddCommGroup (A i)] :
    Nonempty ((∀ i, A i) ≃+ (∀ k, ∀ i : {i // f i = k}, A i.val)) := by
  let g : (∀ i, A i) →+ (∀ k, ∀ i : {i // f i = k}, A i.val) :=
    { toFun := fun x _ i => x i.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective g ⟨fun _ _ h => funext (fun i =>
    congrFun (congrFun h (f i)) ⟨i,rfl⟩),?_⟩⟩
  intro x
  refine ⟨fun i => x (f i) ⟨i,rfl⟩,?_⟩
  funext k i
  obtain ⟨i,rfl⟩ := i
  rfl

theorem combine (p n : I → ℕ) (hp : ∀ i, (p i).Prime) (hn : ∀ i, n i ≠ 0) :
    ∃ (r q : ℕ) (m : Fin r → ℕ), q.Prime ∧ (∀ k, 2 ≤ m k) ∧
      (∀ k, q ∣ m k) ∧ Nonempty ((∀ i, ZMod (p i ^ n i)) ≃+ (∀ k, ZMod (m k))) := by
  classical
  obtain ⟨r,q,f,hq,hf,hs⟩ := slots p hp
  let J := fun k => {i // f i = k}
  let a := fun k (i : J k) => p i.val ^ n i.val
  let m := fun k => ∏ i : J k, a k i
  have hd (k) : q ∣ m k := by
    obtain ⟨i,hi,hi'⟩ := hs k
    have H : p i ∣ a k ⟨i,hi⟩ := dvd_pow_self _ (hn i)
    rw [← hi']
    exact H.trans (dvd_prod_of_mem (a k) (mem_univ _))
  have hm (k) : 0 < m k := prod_pos (fun i _ => pow_pos (hp i.val).pos _)
  refine ⟨r,q,m,hq,fun k => hq.two_le.trans (Nat.le_of_dvd (hm k) (hd k)),hd,?_⟩
  have hc (k) : Pairwise (fun i j : J k => (a k i).Coprime (a k j)) := by
    intro i j hij
    exact Nat.coprime_pow_primes _ _ (hp _) (hp _) (fun h =>
      hij (Subtype.ext (hf _ _ h (i.property.trans j.property.symm))))
  obtain ⟨e⟩ := regroup f (fun i => ZMod (p i ^ n i))
  exact ⟨e.trans (AddEquiv.piCongrRight (fun k =>
    (ZMod.prodEquivPi (a k) (hc k)).toAddEquiv.symm))⟩
end
end Layers
#print axioms Layers.slots
#print axioms Layers.combine
