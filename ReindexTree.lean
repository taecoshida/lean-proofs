module
public import CommonPrime
@[expose] public section

/-! Change the indexing of all independent face switches at once. -/
open Finset HomotopyTypes HomotopyTypes.Blocks VertexCost Real
namespace Layers
noncomputable section
variable {V I J G H : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup H]
    {d : ℕ} {T : Set (Finset V)}

theorem change_group (h : RealizesTree d T G) (e : G ≃+ H) : RealizesTree d T H := by
  obtain ⟨a,b,c,f,g,k,j,⟨u⟩,w⟩ := h
  exact ⟨a,b,c,f,g,k,j,⟨u.trans e⟩,w⟩

def pull (e : I ≃ J) (A : J → Type) [∀ j, AddCommGroup (A j)] :
    (∀ i, A (e i)) ≃+ (∀ j, A j) :=
  { Equiv.piCongrLeft A e with
    map_add' := by
      intro x y
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      simp }

theorem reindex (e : I ≃ J) (m : J → ℕ)
    (hx : Exchanges V d (fun i => m (e i))) : Exchanges V d m := by
  obtain ⟨T,f,g,ht,hf,hg,hfg,h⟩ := hx
  refine ⟨T,f ∘ e.symm,g ∘ e.symm,change_group ht (pull e (fun j => ZMod (m j))),
    hf.comp e.symm.injective,hg.comp e.symm.injective,fun i => hfg _,?_⟩
  intro S
  have he (u : I → Finset V) : (u ∘ e.symm) '' S = u '' (e ⁻¹' S) := by
    rw [Set.image_comp,Equiv.image_symm_eq_preimage]
  rw [he,he]
  let r : {i // i ∉ e ⁻¹' S} ≃ {j // j ∉ S} := e.subtypeEquiv (fun _ => Iff.rfl)
  exact change_group (h _) (pull r (fun j => ZMod (m j.val)))

theorem sized [Fintype I] [Finite G] [Nontrivial G] (hd : 2 ≤ d)
    (m : I → ℕ) (hm : ∀ i, 2 ≤ m i) (e : (∀ k, ZMod (m k)) ≃+ G) :
    ∃ n : ℕ, d+1 ≤ n ∧ (n:ℝ) ≤ alpha d G*d + 420*alpha d G*√d ∧ Exchanges (Fin n) d m := by
  classical
  let b := (Fintype.equivFin I).symm
  have hb := digit_budget (m:=fun i => m (b i)) (fun i => hm _) ((pull b
    (fun j => ZMod (m j))).trans e)
  obtain ⟨t,p,ht,hp,h13,hcap,hu⟩ := capacity hd (alpha_ge G d)
  rw [alpha_pow G hd] at hcap
  refine ⟨t+1+12*p+1,by omega,hu,reindex b _ (blocks_v3 (s:=t+1) hp h13 (by omega) _ (fun _ => hm _) ?_)⟩
  simpa only [Nat.add_sub_cancel,show t+1-2=t-1 by omega,VertexCost.room] using
    Nat.cast_le.mp (hb.trans hcap)
end
end Layers
#print axioms Layers.reindex
#print axioms Layers.sized
