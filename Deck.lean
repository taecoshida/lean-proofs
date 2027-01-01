module
public import Topology
@[expose] public section

noncomputable section
namespace OB
open Finset Module
variable {V T U : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype U]
namespace Complex
variable (X : Complex V T)

theorem free_card (hd : X.Detect) {S : Finset V} (hs : S ≠ univ) :
    Module.IsTorsionFree ℤ (X.H S) := by
  have hex : ∃ v, v ∉ S := by
    by_contra! h
    exact hs (eq_univ_iff_forall.mpr h)
  obtain ⟨v,hv⟩ := hex
  have sat : ∀ (r : ℤ), r ≠ 0 → ∀ z : cycles S, r • z ∈ LinearMap.range (X.d S) →
      z ∈ LinearMap.range (X.d S) := by
    rintro r hr z ⟨x,hx⟩
    have hx' : X.boundary (X.extend S x) = r • z.val := congrArg Subtype.val hx
    have hdiv := hd v r hr (X.extend S x) z.val hx' (by
      intro t ht
      have h : ¬X.tri t ⊆ S := fun e => hv (e ht)
      simp [extend,h])
    have hxs : ∀ t, r ∣ x t := by
      rintro ⟨t,ht⟩
      simpa [extend,ht] using hdiv t
    choose y hy using hxs
    have hxy : x = r • y := by funext t; exact hy t
    rw [hxy,map_smul] at hx
    exact ⟨y,smul_right_injective _ hr hx⟩
  constructor
  intro r hr a b h
  obtain ⟨x,rfl⟩ := (LinearMap.range (X.d S)).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (LinearMap.range (X.d S)).mkQ_surjective b
  dsimp only at h
  rw [← map_smul,← map_smul] at h
  have H := (Submodule.Quotient.eq (LinearMap.range (X.d S))).mp h
  rw [← smul_sub] at H
  exact (Submodule.Quotient.eq _).mpr (sat r hr.ne_zero _ H)

end Complex

def transport (S R : Finset V) (p : Equiv.Perm V) (h : ∀ i, i ∈ S ↔ p i ∈ R) :
    cycles S ≃ₗ[ℤ] cycles R where
  toFun f := ⟨fun i j => f.val (p.symm i) (p.symm j), by
    obtain ⟨a,b,c⟩ := f.property
    refine ⟨fun i j => a _ _,fun i => ?_,fun i hi => fun j => c _ ?_ _⟩
    · exact (p.symm.sum_comp (f.val (p.symm i))).trans (b _)
    · simpa [h] using hi⟩
  invFun f := ⟨fun i j => f.val (p i) (p j), by
    obtain ⟨a,b,c⟩ := f.property
    exact ⟨fun i j => a _ _,fun i => (Equiv.sum_comp p (f.val (p i))).trans (b _),
      fun i hi j => c _ (fun e => hi ((h _).mpr e)) _⟩⟩
  left_inv f := by ext i j; simp
  right_inv f := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def CardEq (X : Complex V T) (Y : Complex V U) (S R : Finset V) :=
  Nonempty (X.H S ≃+ Y.H R) ∧ IsEmpty {z : X.Faces S → ℤ // X.d S z = 0 ∧ z ≠ 0} ∧
    IsEmpty {z : Y.Faces R → ℤ // Y.d R z = 0 ∧ z ≠ 0}

abbrev Cards (V : Type) [Fintype V] [DecidableEq V] :=
  {S : Finset V // S.Nonempty ∧ S ≠ univ}

def Deck (X : Complex V T) (Y : Complex V U) :=
  ∃ e : Equiv.Perm (Cards V), ∀ S, S.val.card = (e S).val.card ∧ CardEq X Y S.val (e S).val

def Match (X : Complex V T) (Y : Complex V U) :=
  ∃ e : Equiv.Perm (Cards V), ∀ S, X.num S.val = Y.num (e S).val ∧
    ∃ p : Equiv.Perm V, ∀ i, i ∈ S.val ↔ p i ∈ (e S).val

theorem deck_of_match {X : Complex V T} {Y : Complex V U}
    (xi : X.Indep) (yi : Y.Indep) (xd : X.Detect) (yd : Y.Detect) (m : Match X Y) :
    Deck X Y := by
  obtain ⟨e,h⟩ := m
  refine ⟨e,?_⟩
  intro S
  obtain ⟨hn,p,hp⟩ := h S
  have hs : S.val.map p.toEmbedding = (e S).val := by
    ext i
    simp only [mem_map,Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨j,hj,rfl⟩; exact (hp _).mp hj,
      fun hi => ⟨p.symm i,(hp _).mpr (by simpa),p.apply_symm_apply i⟩⟩
  refine ⟨by rw [← hs,card_map],?_,?_,?_⟩
  · let := X.free_card xd S.property.2
    let := Y.free_card yd (e S).property.2
    have hr := (transport _ _ p hp).finrank_eq
    rw [← X.rank xi,← Y.rank yi,hn] at hr
    exact ⟨(LinearEquiv.ofFinrankEq (R := ℤ) _ _ (Nat.add_right_cancel hr)).toAddEquiv⟩
  · exact ⟨fun z => z.property.2 (X.inj xi _ (z.property.1.trans (map_zero _).symm))⟩
  · exact ⟨fun z => z.property.2 (Y.inj yi _ (z.property.1.trans (map_zero _).symm))⟩

end OB
