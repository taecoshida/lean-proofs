module
public import PrimeSlots
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

/-! Decreasing invariant factors, padded to any sufficiently large length.
Sort each prime's exponents separately, then apply the Chinese remainder theorem. -/
namespace SingleSlot
open Finset
noncomputable section

def reindex {I J : Type} (e : I ≃ J) (A : J → Type) [∀ j, AddCommGroup (A j)] :
    (∀ j, A j) ≃+ (∀ i, A (e i)) where
  toEquiv := Equiv.piCongrLeft' A e.symm
  map_add' _ _ := by rfl

def swap {I J : Type} (A : I → J → Type) [∀ i j, AddCommGroup (A i j)] :
    (∀ i j, A i j) ≃+ (∀ j i, A i j) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem pad_sort {I : Type} [Fintype I] (p : ℕ) (n : I → ℕ) (l : ℕ)
    (hl : Fintype.card I ≤ l) :
    ∃ v : Fin l → ℕ, Antitone v ∧
      Nonempty ((∀ i, ZMod (p ^ n i)) ≃+ (∀ j, ZMod (p ^ v j))) := by
  classical
  let f : I ↪ Fin l := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hl)
  let d (j : Fin l) := if h : ∃ i, f i = j then n h.choose else 0
  have eq (i : I) : d (f i) = n i := by
    have ex : ∃ k, f k = f i := ⟨i,rfl⟩
    simp only [d,dite_eq_left ex,f.injective ex.choose_spec]
  let b : ∀ i, ZMod (p^d (f i)) ≃+ ZMod (p^n i) := fun i => by rw [eq]
  let g : (∀ j, ZMod (p^d j)) →+ (∀ i, ZMod (p^n i)) :=
    { toFun := fun x i => b i (x (f i))
      map_zero' := by funext i; exact map_zero _
      map_add' := by intro x y; funext i; exact map_add _ _ _ }
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      funext j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := hj
        exact (b i).injective (congrFun h i)
      · exact (ZMod.subsingleton_iff.mpr (show p ^ d j = 1 by simp [d,hj])).elim _ _
    · intro x
      let z := fun (j : Fin l) (i : I) (e : f i = j) => (e ▸ ((b i).symm (x i)) : ZMod (p^d j))
      refine ⟨fun j => if h : ∃ i, f i = j then z j h.choose h.choose_spec else 0,?_⟩
      funext i
      have ex : ∃ k, f k = f i := ⟨i,rfl⟩
      have ez : ∀ k (h : f k = f i), b i (z (f i) k h) = x i := by
        intro k h
        obtain rfl := f.injective h
        exact (b k).apply_symm_apply _
      change b i (if h : ∃ k, f k = f i then z _ h.choose h.choose_spec else 0) = _
      rw [dite_eq_left ex]
      apply ez
  let t := fun j => OrderDual.toDual (d j)
  let e := Tuple.sort t
  exact ⟨d ∘ e,Tuple.monotone_sort t,
    ⟨(AddEquiv.ofBijective g hg).symm.trans (reindex e (fun j => ZMod (p^d j)))⟩⟩

def Chain {l : ℕ} (m : Fin l → ℕ) : Prop :=
  (∀ i, 0 < m i) ∧ ∀ i j, i ≤ j → m j ∣ m i

theorem invariant_factors (G : Type) [AddCommGroup G] [Finite G] :
    ∃ N : ℕ, ∀ l, N ≤ l → ∃ m : Fin l → ℕ, Chain m ∧ Nonempty (G ≃+ (∀ i, ZMod (m i))) := by
  classical
  obtain ⟨I,fi,p,hp,n,⟨g⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let S := univ.image p
  let f := fun i => (⟨p i,mem_image_of_mem p (mem_univ i)⟩ : S)
  have hs (u : S) : u.val.Prime := by
    obtain ⟨i,_,hi⟩ := mem_image.mp u.property
    rw [← hi]
    exact hp i
  refine ⟨Fintype.card I,fun l hl => ?_⟩
  let F := fun u : S => {i // f i = u}
  choose v hv he using fun u : S => pad_sort u.val (fun i : F u => n i.val) l
    ((Fintype.card_subtype_le _).trans hl)
  let b := fun i (u : S) => u.val ^ v u i
  let m := fun i => ∏ u, b i u
  have cop (i) : Pairwise (fun u z : S => (b i u).Coprime (b i z)) :=
    fun u z h => Nat.coprime_pow_primes _ _ (hs _) (hs _) (fun h' => h (Subtype.ext h'))
  have e (u : S) (i : F u) : ZMod (p i.val ^ n i.val) ≃+ ZMod (u.val ^ n i.val) := by
    rw [show p i.val = u.val from congrArg Subtype.val i.property]
  obtain ⟨k⟩ := Layers.regroup f (fun i => ZMod (p i ^ n i))
  let t := AddEquiv.piCongrRight (fun u => (AddEquiv.piCongrRight (e u)).trans (he u).some)
  let z := AddEquiv.piCongrRight (fun i => (ZMod.prodEquivPi (b i) (cop i)).toAddEquiv.symm)
  refine ⟨m,⟨fun i => prod_pos (fun u _ => pow_pos (hs u).pos _),?_⟩,
    ⟨((((g.trans (DirectSum.addEquivProd _)).trans k).trans t).trans
      (swap (fun u i => ZMod (b i u)))).trans z⟩⟩
  intro i j hij
  exact prod_dvd_prod_of_dvd _ _ (fun u _ => pow_dvd_pow _ (hv u hij))
end
end SingleSlot
#print axioms SingleSlot.invariant_factors
