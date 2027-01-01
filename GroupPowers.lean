module
public import ProductCoker
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

variable {I : Type} {n : I → ℕ} {S : ∀ i, Level m (n i)} {B : I → Type}


theorem glue [Fintype I] [Nonempty I] {Z : I → Type} [∀ i, AddCommGroup (Z i)]
    (hs : Apart d S) (h : ∀ i, Has q d (n i) (Z i)) :
    Has q d m (∀ i, Z i) := by
  unfold Has at h
  choose B inst hn c hc using h
  let := inst
  have hj : Nonempty (Combined d S B) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨.inl ⟨i,(hn i).some⟩⟩
  refine ⟨_,inferInstance,hj,combine S c,?_⟩
  obtain ⟨e⟩ := product_coker hs c
  cases q
  · obtain ⟨f⟩ := tors_equiv e
    obtain ⟨g⟩ := tors_pi (fun i => cok (c i))
    have hh : ∀ i, Nonempty (tors (cok (c i)) ≃+ Z i) := hc
    exact ⟨f.trans (g.trans (AddEquiv.piCongrRight (fun i => (hh i).some)))⟩
  have hh : ∀ i, LinearIndependent ℤ (coords (c i)) ∧ Nonempty (cok (c i) ≃+ Z i) := hc
  exact ⟨independent_sum hs c (fun i => (hh i).1),
    ⟨e.toAddEquiv.trans (AddEquiv.piCongrRight (fun i => (hh i).2.some))⟩⟩

abbrev PowG (G : Type) (r : ℕ) := Fin r → G

theorem glue_powers [Fintype I] [Nonempty I] {r : I → ℕ}
    (hs : Apart d S) (h : ∀ i, Has q d (n i) (PowG G (r i))) :
    Has q d m (PowG G (∑ i, r i)) := by
  let f : (∀ i, PowG G (r i)) ≃+ ((Σ i, Fin (r i)) → G) :=
    { toFun := fun z p => z p.1 p.2
      invFun := fun z i j => z ⟨i,j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma])
  exact has_congr (f.trans (AddEquiv.arrowCongr e (AddEquiv.refl G)))
    (glue (Z:=fun i => PowG G (r i)) hs h)

theorem many {P : Finset (Level m k)} {a r : ℕ}
    (h : Has q d k (PowG G r)) (hp : Separated d P) (ha : 1 ≤ a) (hle : a ≤ P.card) :
    Has q d m (PowG G (a*r)) := by
  obtain ⟨Q,hQ,hc⟩ := exists_subset_card_eq hle
  have : Nonempty ↥Q := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact ⟨⟨i,hi⟩⟩
  have hs : Apart d (n:=fun _ : ↥Q => k) (fun i => i.val) := by
    intro i j hij
    exact hp _ (hQ i.property) _ (hQ j.property) (fun e => hij (Subtype.ext e))
  have he : (∑ _ : ↥Q, r) = a*r := by rw [sum_const,card_univ,Fintype.card_coe,hc,smul_eq_mul]
  rw [← he]
  exact glue_powers (r:=fun _ => r) hs (fun _ => h)

#print axioms glue
#print axioms many
end
end PowerPack
