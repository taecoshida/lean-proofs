module
public import BlockSums
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

variable {I : Type} {n : I → ℕ} {S : ∀ i, Level m (n i)} {B : I → Type}
variable [Fintype I] [∀ i, Fintype (B i)] (hs : Apart d S) (c : ∀ i, B i → C (n i) d)

include hs
theorem relations_sum : rel (combine S c) = (splitMap S c).ker := by
  ext y
  rw [LinearMap.mem_ker,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x,rfl⟩
    funext i
    change (Submodule.Quotient.mk (fun r =>
      (∑ j, x j • coords (combine S c) j) (embedR (S i) r)) : cok (c i)) = 0
    rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun b => x (.inl ⟨i,b⟩),funext (fun r => (block_sum hs c x i r).symm)⟩
  intro he
  have hk (i : I) : ∃ f : B i → ℤ, (∑ b, f b • coords (c i) b) =
      fun r => y (embedR (S i) r) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,← Submodule.Quotient.mk_eq_zero]
    exact congrFun he i
  choose f hf using hk
  let x : Combined d S B → ℤ := Sum.elim (fun j => f j.1 j.2) (fun r => y r.val)
  refine ⟨x,?_⟩
  funext r
  by_cases hr : r ∈ Set.range (loc S)
  · obtain ⟨⟨i,s⟩,rfl⟩ := hr
    exact (block_sum hs c x i s).trans (congrFun (hf i) s)
  exact extra_sum c x ⟨r,hr⟩

theorem product_coker : Nonempty (cok (combine S c) ≃ₗ[ℤ] (∀ i, cok (c i))) :=
  ⟨(Submodule.quotEquivOfEq _ _ (relations_sum hs c)).trans
    ((splitMap S c).quotKerEquivOfSurjective (onto hs c))⟩

omit hs [∀ i, Fintype (B i)] in
theorem tors_pi (Z : I → Type) [∀ i, AddCommGroup (Z i)] :
    Nonempty (tors (∀ i, Z i) ≃+ (∀ i, tors (Z i))) := by
  let f : tors (∀ i, Z i) →+ (∀ i, tors (Z i)) :=
    { toFun := fun x i => torMap (LinearMap.proj i) x
      map_zero' := by funext i; exact Subtype.ext rfl
      map_add' := by intros; funext i; exact Subtype.ext rfl }
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))
  intro y
  let z := fun i => (y i).val
  choose a ha using fun i => (Submodule.mem_torsion_iff _).mp (y i).property
  have hz : z ∈ Submodule.torsion ℤ (∀ i, Z i) := by
    refine (Submodule.mem_torsion_iff _).mpr ⟨∏ i, a i,?_⟩
    funext i
    obtain ⟨u,hu⟩ := dvd_prod_of_mem a (mem_univ i)
    rw [hu,mul_comm,mul_smul]
    change u.val • (a i).val • (y i).val = 0
    rw [show (a i).val • (y i).val = 0 from ha i,smul_zero]
  exact ⟨⟨z,hz⟩,rfl⟩

#print axioms product_coker
#print axioms tors_pi
end
end PowerPack
