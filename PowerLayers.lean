module
public import ModExact
@[expose] public section


/-! The paper's layer number a+1 is the mod-p dimension of p^a A. -/
open Module
namespace Layers
noncomputable section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : ℕ)
def powerMap (f : A →ₗ[ℤ] B) : multiples q A →ₗ[ℤ] multiples q B :=
  f.restrict (by rintro _ ⟨x,rfl⟩; exact ⟨f x,(map_smul f (q:ℤ) x).symm⟩)

theorem power_surj {f : A →ₗ[ℤ] B} (hs : Function.Surjective f) :
    Function.Surjective (powerMap q f) := by
  rintro ⟨_,y,rfl⟩
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨⟨(q:ℤ) • x,x,rfl⟩,Subtype.ext (map_smul f (q:ℤ) x)⟩

variable (p : ℕ) [Fact p.Prime]

def width (A : Type) [AddCommGroup A] (a : ℕ) := dim p ↥(multiples (p^a) A)

omit [Fact p.Prime] in
theorem mod_pow_left (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A) (h : ∀ x, g (f x) = x) :
    Function.Injective (modMap p (powerMap q f)) := by
  refine Function.LeftInverse.injective (g:=modMap p (powerMap q g)) ?_
  intro x
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ModN.mkQ p (powerMap q g (powerMap q f u)) = ModN.mkQ p u
  exact congrArg (ModN.mkQ p) (Subtype.ext (h u.val))

theorem width_equiv (e : A ≃+ B) (a : ℕ) : width p A a = width p B a := by
  let f := e.toIntLinearEquiv.toLinearMap
  let g := e.symm.toIntLinearEquiv.toLinearMap
  let l := modMap p (powerMap (p^a) f)
  have hb : Function.Bijective l := ⟨mod_pow_left _ p f g e.symm_apply_apply,
    mod_surj _ (power_surj _ e.surjective)⟩
  exact (LinearEquiv.ofBijective l hb).finrank_eq

theorem width_prod (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] (a : ℕ) :
    width p (A × B) a = width p B a + width p A a := by
  let r := p^a
  let j := LinearMap.inl ℤ A B
  let π := LinearMap.snd ℤ A B
  have hs : Function.Surjective π := fun b => ⟨(0,b),rfl⟩
  have he : (powerMap r j).range = (powerMap r π).ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (by rfl)
    · intro hx
      have h0 : x.val.2 = 0 := congrArg Subtype.val (show powerMap r π x = 0 from hx)
      refine ⟨powerMap r (LinearMap.fst ℤ A B) x,Subtype.ext ?_⟩
      change (x.val.1,0) = x.val
      exact Prod.ext rfl h0.symm
  have hh := dimension p _ _ he (power_surj _ hs)
  rw [LinearMap.finrank_range_of_inj (mod_pow_left r p j (LinearMap.fst ℤ A B) (fun _ => rfl))] at hh
  exact hh.symm

theorem width_free (k a : ℕ) : width p (Fin k → ℤ) a = k := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h : ((p^a:ℕ):ℤ) ≠ 0 := by positivity
  have hi : Function.Injective (LinearMap.lsmul ℤ (Fin k → ℤ) ((p^a:ℕ):ℤ)) :=
    fun _ _ he => smul_right_injective _ h he
  rw [width,free_dim,multiples,LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]
end
end Layers
#print axioms Layers.width_equiv
#print axioms Layers.width_prod
#print axioms Layers.width_free
