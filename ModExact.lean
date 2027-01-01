module
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FreeModule.PID
@[expose] public section


/-! Right exactness modulo p for abelian groups. -/
open Module
namespace Layers
noncomputable section
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (p : ℕ)
abbrev multiples (A : Type) [AddCommGroup A] := (LinearMap.lsmul ℤ A (p:ℤ)).range

def modMap (f : A →ₗ[ℤ] B) : ModN A p →ₗ[ZMod p] ModN B p :=
  (Submodule.mapQ (multiples p A) (multiples p B) f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_smul f (p:ℤ) x).symm⟩)).toAddMonoidHom.toZModLinearMap p

@[simp] theorem mod_mk (f : A →ₗ[ℤ] B) (x : A) :
    modMap p f (ModN.mkQ p x) = ModN.mkQ p (f x) := rfl

theorem mod_surj {f : A →ₗ[ℤ] B} (hs : Function.Surjective f) :
    Function.Surjective (modMap p f) := by
  intro y
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨ModN.mkQ p x,rfl⟩

theorem right_exact (g : C →ₗ[ℤ] A) (f : A →ₗ[ℤ] B)
    (he : g.range = f.ker) (hs : Function.Surjective f) :
    (modMap p g).range = (modMap p f).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hz : f (g z) = 0 := by rw [← LinearMap.mem_ker,← he]; exact ⟨z,rfl⟩
    change ModN.mkQ p (f (g z)) = 0
    rw [hz,map_zero]
  · obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro hy
    change (Submodule.Quotient.mk (f y) : ModN B p) = 0 at hy
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨u,rfl⟩ := hs z
    have h : y - (p:ℤ) • u ∈ g.range := by
      rw [he,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
      exact hz.symm
    obtain ⟨v,hv⟩ := h
    refine ⟨ModN.mkQ p v,?_⟩
    rw [mod_mk,hv,map_sub,show ModN.mkQ p ((p:ℤ) • u) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩,sub_zero]
    rfl

variable [Fact p.Prime]
def dim (A : Type) [AddCommGroup A] := finrank (ZMod p) (ModN A p)

theorem free_dim (A : Type) [AddCommGroup A] [Module.Finite ℤ A] [Module.Free ℤ A] :
    dim p A = finrank ℤ A := by
  let b := Module.Free.chooseBasis ℤ A
  rw [dim,finrank_eq_card_basis (ModN.basis b),finrank_eq_card_basis b]

theorem dimension [Module.Finite ℤ A] (g : C →ₗ[ℤ] A) (f : A →ₗ[ℤ] B)
    (he : g.range = f.ker) (hs : Function.Surjective f) :
    dim p B + finrank (ZMod p) (modMap p g).range = dim p A := by
  have h := (modMap p f).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr (mod_surj p hs),finrank_top,← right_exact p g f he hs] at h
end
end Layers
#print axioms Layers.dimension
