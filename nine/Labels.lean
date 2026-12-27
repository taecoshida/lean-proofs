import Converse

/-! Labelled triples already determine the triangle set. -/
namespace OB
open Finset Module
variable {V T U : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype U]

omit [Fintype V] in
theorem face_test (X : Complex V T) {S : Finset V} (hs : S.card = 3) :
    S ∈ Set.range X.tri ↔ 0 < X.num S := by
  rw [Complex.num,Fintype.card_pos_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t,Subset.rfl⟩⟩
  · rintro ⟨⟨t,ht⟩⟩
    exact ⟨t,Finset.eq_of_subset_of_card_le ht (by rw [hs]; exact (X.size t).ge)⟩

theorem recover {X : Complex V T} {Y : Complex V U}
    (xi : X.Indep) (yi : Y.Indep)
    (labels : ∀ S : Finset V, S.card = 3 → finrank ℤ (X.H S) = finrank ℤ (Y.H S)) :
    Set.range X.tri = Set.range Y.tri := by
  ext S
  by_cases h : S.card = 3
  · have hn := (X.rank xi S).trans (Y.rank yi S).symm
    rw [labels S h] at hn
    rw [face_test X h,face_test Y h,Nat.add_left_cancel hn]
  · constructor
    · rintro ⟨t,rfl⟩; exact (h (X.size t)).elim
    · rintro ⟨t,rfl⟩; exact (h (Y.size t)).elim

theorem labelled {X : Complex V T} {Y : Complex V U} (n : 3 < Fintype.card V)
    (xt : X.Tree) (yt : Y.Tree)
    (cards : ∀ S : Cards V, S.val.card = 3 → Nonempty (X.H S.val ≃+ Y.H S.val)) :
    Set.range X.tri = Set.range Y.tri := by
  apply recover xt.1 yt.1
  intro S h
  have hn : S ≠ univ := fun e => (show S.card < (univ : Finset V).card by
    rw [card_univ,h]; exact n).ne (congrArg Finset.card e)
  obtain ⟨f⟩ := cards ⟨S,card_pos.mp (by rw [h]; decide),hn⟩ h
  exact f.toIntLinearEquiv.finrank_eq
end OB
#print axioms OB.face_test
#print axioms OB.recover
#print axioms OB.labelled
