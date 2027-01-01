module
public import MixedBlocks
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

variable {I : Type} {n : I → ℕ} {S : ∀ i, Level m (n i)} {B : I → Type}
variable [Fintype I] [∀ i, Fintype (B i)] (hs : Apart d S) (c : ∀ i, B i → C (n i) d)

include hs in
theorem block_sum (x : Combined d S B → ℤ) (i : I) (r : R (n i) d) :
    (∑ j, x j • coords (combine S c) j) (embedR (S i) r) =
      (∑ b, x (.inl ⟨i,b⟩) • coords (c i) b) r := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Pi.add_apply,Finset.sum_apply,
    Finset.sum_apply,sum_eq_single i]
  · rw [Finset.sum_apply,Finset.sum_apply]
    simp only [Pi.smul_apply,other,smul_zero,sum_const_zero,add_zero]
    exact sum_congr rfl (fun j _ => congrArg (x (.inl ⟨i,j⟩) • ·) (diagonal (S i) r (c i j)))
  · intro j _ hn
    rw [Finset.sum_apply]
    exact sum_eq_zero (fun b _ => by rw [Pi.smul_apply,off hs c hn.symm,smul_zero])
  simp

theorem extra_sum (x : Combined d S B → ℤ) (r : FreeRow d S) :
    (∑ j, x j • coords (combine S c) j) r.val = x (.inr r) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Pi.add_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,extra,extra_id,smul_zero,sum_const_zero,zero_add]
  simp

include hs in
theorem independent_sum (hi : ∀ i, LinearIndependent ℤ (coords (c i))) :
    LinearIndependent ℤ (coords (combine S c)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx j
  rcases j with ⟨i,b⟩|r
  · refine Fintype.linearIndependent_iff.mp (hi i) (fun a => x (.inl ⟨i,a⟩)) ?_ b
    funext r
    rw [← block_sum hs c x i r,hx]; rfl
  rw [← extra_sum c x r,hx]; rfl

def splitMap (S : ∀ i, Level m (n i)) (c : ∀ i, B i → C (n i) d) :
    (R m d → ℤ) →ₗ[ℤ] (∀ i, cok (c i)) where
  toFun y i := (rel (c i)).mkQ (fun r => y (embedR (S i) r))
  map_add' x y := by
    funext i
    exact map_add (rel (c i)).mkQ (fun r => x (embedR (S i) r)) (fun r => y (embedR (S i) r))
  map_smul' a x := by
    funext i
    exact map_smul (rel (c i)).mkQ a (fun r => x (embedR (S i) r))

omit [Fintype I] [∀ i, Fintype (B i)] in
include hs in
theorem onto : Function.Surjective (splitMap S c) := by
  intro y
  choose f hf using fun i => Submodule.Quotient.mk_surjective _ (y i)
  let a : (Σ i, R (n i) d) → ℤ := fun p => f p.1 p.2
  let z := Function.extend (loc S) a (fun _ => 0)
  refine ⟨z,?_⟩
  funext i
  have he : (fun r => z (embedR (S i) r)) = f i := by
    funext r
    exact (loc_inj hs).extend_apply a (fun _ => 0) ⟨i,r⟩
  change (rel (c i)).mkQ (fun r => z (embedR (S i) r)) = _
  rw [he]
  exact hf i

#print axioms independent_sum
end
end PowerPack
