import TwoDegrees
open HomotopyTypes Layers Finset Module Triangular
open scoped Classical
namespace SingleSlot
namespace Degrees
noncomputable section
variable {I X : Type} {d n k l : ℕ} {Y Z : Faces n} {e : Options n k I}


variable [Fintype I]
def selected (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ) (S : Set (Fin k × I)) :
    (↥(total l S) → ℤ) →ₗ[ℤ] Lattice k l :=
  Fintype.linearCombination ℤ (fun u => columns b a u.val)

theorem selected_range (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (S : Set (Fin k × I)) :
    (selected b a S).range = subgroup (columns b a) (total l S) := by
  rw [selected,Fintype.range_linearCombination,subgroup]
  congr 1
  ext z
  exact ⟨fun ⟨u,h⟩ => ⟨_,u.property,h⟩,fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩⟩

theorem balance (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (S : Set (Fin k × I)) :
    finrank ℤ (selected b a S).ker + k =
    S.ncard + finrank ℤ (quotient (columns b a) (total l S)) := by
  have h := (selected b a S).finrank_range_add_finrank_ker
  rw [selected_range,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_total] at h
  have hh := (subgroup (columns b a) (total l S)).finrank_quotient_add_finrank
  have hr : finrank ℤ (Lattice k l) = k*l+k := by
    rw [finrank_pi_fintype]; simp [K,mul_add]
  rw [hr] at hh
  unfold quotient
  omega

theorem kernel_iso {A : Type} [AddCommGroup A] [Finite A] (hy : RealizesTree d Y A)
    (hf : full d Z) (hb : ∀ F ∈ Z, F.card ≤ d+1)
    (b : Fin k → Fin l → ℕ) (a : I → Fin k → Fin l → ℕ)
    (S : Set (Fin k × I))
    (hc : (tops d Z).card + k = (n-1).choose d + S.ncard)
    (hi : Homology Z d ≃+ quotient (columns b a) (total l S)) :
    Nonempty (Homology Z (d+1) ≃+ (selected b a S).ker) := by
  have he := euler hf
  rw [full_rank hf hy,hi.toIntLinearEquiv.finrank_eq] at he
  have hx := balance b a S
  have hr : finrank ℤ (cycles Z (d+1)) = finrank ℤ (selected b a S).ker := by omega
  exact ⟨((topIso hb).trans (LinearEquiv.ofFinrankEq _ _ hr)).toAddEquiv⟩
end
end Degrees
end SingleSlot
#print axioms SingleSlot.Degrees.kernel_iso
