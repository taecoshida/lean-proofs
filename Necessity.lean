module
public import AddedFaces
public import WidthLoss
@[expose] public section

/-! Necessary conditions without any vertex-capacity hypothesis.
The face difference bound also works for groups with a free part. -/
open Finset Module HomotopyTypes
open scoped Classical
namespace Layers
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {X Y : Set (Finset V)} {d k : ℕ}

def full (d : ℕ) (Y : Set (Finset V)) := ∀ F : Finset V, F.card = d → F ∈ Y

theorem kernel_estimate (h : Y ⊆ X) (hy : full d Y) (p : ℕ) [Fact p.Prime] (a : ℕ) :
    width p (Homology X d) a ≤ width p (Homology Y d) a ∧
    width p (Homology Y d) a ≤ width p (Homology X d) a + (extra d Y X).card := by
  have hh := loss p a _ _ (exact_faces h hy) (push_surj h hy)
  rwa [finrank_pi,Fintype.card_coe] at hh

theorem necessity (h : Y ⊆ X) (hy : full d Y)
    (hc : (tops d Y).card + k = (tops d X).card)
    (G T : Type) [AddCommGroup G] [AddCommGroup T] [Finite T]
    (e : Homology Y d ≃+ ((Fin k → ℤ) × T)) (u : Homology X d ≃+ G)
    (p : ℕ) [Fact p.Prime] (a : ℕ) :
    width p T a ≤ width p G a ∧ width p G a ≤ width p T a + k := by
  have hs : tops d Y ⊆ tops d X := fun _ hi =>
    mem_tops.mpr ⟨h (mem_tops.mp hi).1,(mem_tops.mp hi).2⟩
  have hh := kernel_estimate h hy p a
  rw [extra,card_sdiff_of_subset hs,← hc,Nat.add_sub_cancel_left,
    width_equiv p u,width_equiv p e,width_prod,width_free] at hh
  omega

theorem face_difference (hx : full d X) (hy : full d Y) (p : ℕ) [Fact p.Prime] (a : ℕ) :
    width p (Homology X d) a ≤ width p (Homology Y d) a + (extra d X Y).card := by
  have hi : full d (X ∩ Y) := fun F hf => ⟨hx F hf,hy F hf⟩
  have he : extra d (X ∩ Y) Y = extra d X Y := by
    ext F
    simp only [extra,mem_sdiff,mem_tops,Set.mem_inter_iff]
    tauto
  rw [← he]
  exact (kernel_estimate Set.inter_subset_left hi p a).1.trans
    (kernel_estimate Set.inter_subset_right hi p a).2

theorem common_bound {I : Type} (Z : I → Set (Finset V)) (hi : ∀ i, full d (Z i))
    (hc : ∀ i, (tops d (⋂ j, Z j)).card + k = (tops d (Z i)).card)
    (i j : I) (p : ℕ) [Fact p.Prime] (a : ℕ) :
    width p (Homology (Z i) d) a ≤ width p (Homology (Z j) d) a + k := by
  have hy : full d (⋂ i, Z i) := fun F hf => Set.mem_iInter.mpr (fun l => hi l F hf)
  have hs : tops d (⋂ l, Z l) ⊆ tops d (Z j) := fun _ h =>
    mem_tops.mpr ⟨Set.iInter_subset Z j (mem_tops.mp h).1,(mem_tops.mp h).2⟩
  have h := (kernel_estimate (Set.iInter_subset Z i) hy p a).1.trans
    (kernel_estimate (Set.iInter_subset Z j) hy p a).2
  rwa [extra,card_sdiff_of_subset hs,← hc j,Nat.add_sub_cancel_left] at h
end
end Layers
#print axioms Layers.necessity
#print axioms Layers.face_difference
#print axioms Layers.common_bound
