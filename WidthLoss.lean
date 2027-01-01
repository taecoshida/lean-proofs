module
public import PowerLayers
@[expose] public section


/-! Restrict a presentation of the kernel to the inverse image of
the p-power subgroup. This bounds every layer simultaneously, without
requiring the kernel to be free. -/
open Module
namespace Layers
noncomputable section
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [Module.Finite ℤ A] [Module.Finite ℤ C] [Module.Free ℤ C]

theorem loss (p : ℕ) [Fact p.Prime] (a : ℕ) (g : C →ₗ[ℤ] A) (f : A →ₗ[ℤ] B)
    (he : g.range = f.ker) (hs : Function.Surjective f) :
    width p B a ≤ width p A a ∧ width p A a ≤ width p B a + finrank ℤ C := by
  let D := multiples (p^a) A
  let U := D.comap g
  let j : U →ₗ[ℤ] D := g.restrict (fun _ hx => hx)
  have he' : j.range = (powerMap (p^a) f).ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have hz : g y.val ∈ f.ker := by rw [← he]; exact ⟨y.val,rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp hz)
    · intro hx
      have hz : x.val ∈ g.range := by
        rw [he,LinearMap.mem_ker]
        exact congrArg Subtype.val (show powerMap (p^a) f x = 0 from hx)
      obtain ⟨y,hy⟩ := hz
      have hu : y ∈ U := by rw [Submodule.mem_comap,hy]; exact x.property
      exact ⟨⟨y,hu⟩,Subtype.ext hy⟩
  have hh := dimension p j _ he' (power_surj _ hs)
  have ht := LinearMap.finrank_range_le (modMap p j)
  have hc := LinearMap.finrank_le_finrank_of_injective U.subtype_injective
  have hd : finrank (ZMod p) (ModN U p) = finrank ℤ U := free_dim p _
  unfold width
  rw [← hh]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (ht.trans (hd.le.trans hc)) _⟩

theorem necessary (p : ℕ) [Fact p.Prime] (a : ℕ) {k : ℕ}
    (g : (Fin k → ℤ) →ₗ[ℤ] A) (f : A →ₗ[ℤ] B)
    (he : g.range = f.ker) (hs : Function.Surjective f)
    (T : Type) [AddCommGroup T] [Finite T] (e : A ≃+ ((Fin k → ℤ) × T)) :
    width p T a ≤ width p B a ∧ width p B a ≤ width p T a + k := by
  have hh := loss p a g f he hs
  rw [width_equiv p e,width_prod,width_free,finrank_pi,Fintype.card_fin] at hh
  omega
end
end Layers
#print axioms Layers.loss
#print axioms Layers.necessary
