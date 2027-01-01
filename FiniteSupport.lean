module
public import PowerLayers
public import Profiles
@[expose] public section

/-! The actual group layers are antitone and have finite support.
No decomposition into a list of invariant factors is needed. -/
open Module
namespace Layers
noncomputable section
variable (G : Type) [AddCommGroup G] (p a : ℕ)
abbrev level (a : ℕ) := multiples (p^a) G

theorem step_spec (x : G) :
    x ∈ level G p (a+1) ↔ ∃ y : level G p a, (p:ℤ) • y.val = x := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨⟨_,y,rfl⟩,?_⟩
    change (p:ℤ) • ((↑(p^a:ℕ):ℤ) • y) = (↑(p^(a+1):ℕ):ℤ) • y
    rw [← mul_smul,pow_succ',Nat.cast_mul]
  · rintro ⟨⟨_,y,rfl⟩,rfl⟩
    refine ⟨y,?_⟩
    change (↑(p^(a+1):ℕ):ℤ) • y = (p:ℤ) • ((↑(p^a:ℕ):ℤ) • y)
    rw [← mul_smul,pow_succ',Nat.cast_mul]

def step : level G p a →ₗ[ℤ] level G p (a+1) :=
  (((p:ℤ) • (level G p a).subtype)).codRestrict _
    (fun x => (step_spec G p a _).mpr ⟨x,rfl⟩)

theorem step_surj : Function.Surjective (step G p a) := by
  intro x
  obtain ⟨y,hy⟩ := (step_spec G p a _).mp x.property
  exact ⟨y,Subtype.ext hy⟩

theorem down : level G p (a+1) ≤ level G p a := by
  intro x hx
  obtain ⟨y,rfl⟩ := (step_spec G p a _).mp hx
  exact Submodule.smul_mem _ _ y.property

variable [Fact p.Prime] [Finite G]
theorem antitone : Antitone (width p G) := by
  apply antitone_nat_of_succ_le
  intro n
  exact LinearMap.finrank_le_finrank_of_surjective (mod_surj p (step_surj G p n))

theorem level_drop (h : 0 < width p G a) :
    Nat.card ↥(level G p (a+1)) < Nat.card ↥(level G p a) := by
  let D := level G p a
  have : Nontrivial (ModN D p) := finrank_pos_iff.mp h
  have hn : ¬Function.Surjective (Submodule.inclusion (down G p a)) := by
    intro hs
    obtain ⟨z,hz⟩ := exists_ne (0 : ModN D p)
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y,rfl⟩ := hs x
    obtain ⟨u,hu⟩ := (step_spec G p a y.val).mp y.property
    exact hz ((Submodule.Quotient.mk_eq_zero _).mpr ⟨u,Subtype.ext hu⟩)
  let := Fintype.ofFinite ↥(level G p a)
  let := Fintype.ofFinite ↥(level G p (a+1))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _ (Submodule.inclusion_injective _) hn

theorem index_bound (h : 0 < width p G a) :
    Nat.card ↥(level G p a) + a ≤ Nat.card G := by
  induction a with
  | zero => exact Nat.card_le_card_of_injective _ (level G p 0).subtype_injective
  | succ a ih =>
    have h' := h.trans_le (antitone G p (Nat.le_succ a))
    have := level_drop G p a h'
    have := ih h'
    omega

theorem prime_bound (h : 0 < width p G a) : p ≤ Nat.card G := by
  let D := level G p a
  have : Nontrivial (ModN D p) := finrank_pos_iff.mp h
  obtain ⟨z,hz⟩ := exists_ne (0 : ModN D p)
  have hi := Nat.card_le_card_of_injective _ (smul_left_injective (ZMod p) hz)
  rw [Nat.card_eq_fintype_card,ZMod.card] at hi
  exact hi.trans ((Nat.card_le_card_of_surjective _ (Submodule.Quotient.mk_surjective _)).trans
    (Nat.card_le_card_of_injective _ D.subtype_injective))

def profile (G : Type) [AddCommGroup G] (q : Nat.Primes) (b : ℕ) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  width q.val G b

theorem genuine : FaceExchange.Profile (profile G) := by
  constructor
  · intro q
    have : Fact q.val.Prime := ⟨q.property⟩
    exact antitone G q.val
  let f : Nat.Primes × ℕ → ℕ × ℕ := fun x => (x.1.val,x.2)
  have hi : Function.Injective f := fun x y he => Prod.ext
    (Subtype.ext (congrArg Prod.fst he)) (congrArg (@Prod.snd ℕ ℕ) he)
  refine (((Set.finite_Iic (Nat.card G)).prod (Set.finite_Iic (Nat.card G))).preimage hi.injOn).subset ?_
  rintro ⟨q,b⟩ hb
  have : Fact q.val.Prime := ⟨q.property⟩
  have hp : 0 < width q.val G b := Nat.pos_of_ne_zero hb
  exact ⟨prime_bound G q.val b hp,(Nat.le_add_left _ _).trans (index_bound G q.val b hp)⟩
end
end Layers
#print axioms Layers.genuine
