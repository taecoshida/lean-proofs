import NineChecks

/-! Two simultaneous column changes with independent gains of two. -/
namespace NineDeck
noncomputable section
open OB Matrix Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def pairCut (X : Complex V T) (B E : Matrix T T ℤ) (v w : T → ℤ)
    (hi : B * E = 1) (hc : B * table X = twice v w)
    (hv : v 0 = 1 ∧ w 0 = 0 ∧ v 1 = 0 ∧ w 1 = 1) :
    Cut X (fun _ : Fin 2 => 2) where
  E := (coords.trans (inverseEquiv B E hi)).symm
  l := { toFun := fun x => ![x 0,x 1]
         map_add' := by intros; funext i; fin_cases i <;> rfl
         map_smul' := by intros; funext i; fin_cases i <;> rfl }
  right := fun y => ⟨fun i => if i = 0 then y 0 else y 1, by funext i; fin_cases i <;> rfl⟩
  c := { toFun := fun a i => v i * a 0 + w i * a 1
         map_add' := by intro a b; funext i; simp only [Pi.add_apply,mul_add]; ring
         map_smul' := by
           intro r a; funext i
           change v i * (r * a 0) + w i * (r * a 1) = r * (v i * a 0 + w i * a 1)
           ring }
  change := by
    intro x
    change B *ᵥ coords (X.A x) = x + fun i => v i * x 0 + w i * x 1
    rw [act,mulVec_mulVec,hc,twice,update,add_mulVec,add_mulVec,one_mulVec,add_assoc]
    congr 1
    funext i
    simp [mulVec,dotProduct,ite_mul]
  gain := by
    intro a i
    obtain ⟨h1,h2,h3,h4⟩ := hv
    fin_cases i
    · change a 0 + (v 0 * a 0 + w 0 * a 1) = ((2 : ℕ) : ℤ) * a 0
      rw [h1,h2]; ring
    · change a 1 + (v 1 * a 0 + w 1 * a 1) = ((2 : ℕ) : ℤ) * a 1
      rw [h3,h4]; ring

theorem pairReadable (X : Complex V T) (B E : Matrix T T ℤ) (v w : T → ℤ)
    (hi : B * E = 1) (hc : B * table X = twice v w)
    (hv : v 0 = 1 ∧ w 0 = 0 ∧ v 1 = 0 ∧ w 1 = 1)
    (h : ∀ u : V, (∃ t : T, u ∈ X.tri t ∧ v t = 0 ∧ w t = 1) ∧
      (∃ t : T, u ∈ X.tri t ∧ v t = 1 ∧ w t = 1)) :
    (pairCut X B E v w hi hc hv).Readable := by
  let F := pairCut X B E v w hi hc hv
  intro u r _ x y he ht i
  have k := F.change x
  rw [he,map_smul] at k
  have dv (t : T) (hu : u ∈ X.tri t) : r ∣ v t * x 0 + w t * x 1 := by
    have kk : r * F.E.symm y t = x t + (v t * x 0 + w t * x 1) := congrFun k t
    obtain ⟨b,hb⟩ := ht t hu
    refine ⟨F.E.symm y t - b,?_⟩
    rw [mul_sub,kk,← hb]; ring
  obtain ⟨⟨t,ht1,ht2,ht3⟩,⟨s,hs1,hs2,hs3⟩⟩ := h u
  have h1 : r ∣ x 1 := by simpa [ht2,ht3] using dv t ht1
  have h2 : r ∣ x 0 + x 1 := by simpa [hs2,hs3] using dv s hs1
  fin_cases i
  · change r ∣ x 0
    simpa using dvd_sub h2 h1
  · exact h1

namespace Case2
def F := pairCut X left right change second inv_ok col_ok (by decide +kernel)
theorem visible : F.Readable := pairReadable _ _ _ _ _ _ _ _ cover
end Case2
end
end NineDeck
#print axioms NineDeck.pairReadable
#print axioms NineDeck.Case2.visible
