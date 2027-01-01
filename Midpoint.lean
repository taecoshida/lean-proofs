module
public import TwoSides
@[expose] public section


open Finset Ordered PinnedSource BoxTransfer Renormalization Links MeasureTheory
open scoped Classical
namespace Shore
noncomputable section
variable {n d s t r : ℕ} {x y z : Site d} {η ξ : Config d} {p q u : unitInterval}
variable {A B C D F K L S T U V W : Finset (Site d)}

variable {e : ℝ}
def quota (d r : ℕ) := (2*(r+2)+1)^d
def plentiful (d : ℕ) (p : unitInterval) (e : ℝ) (r : ℕ) :=
  ∀ x : Site d, (law d p).real {η | barren x r η} ≤ e*e

theorem outside (he : e < 1) (hx : x ∉ padded U r)
    (hl : rare T p e (left W U (island W x r))) : False := by
  have hn (A : World d) : ¬left W U (island W x r) A := by
    rintro ⟨i,hi,hu,_⟩
    cases reached.mp hi with
    | start hm => exact no_pad hx (dry hm).1 hu
    | move hm ha he =>
      have hh : reach (A ∩ U) (island W x r) ⊆ island W x r :=
        least (Subset.refl _) fun _ hh ha => (no_pad hx (dry hh).1 (mem_inter.mp ha).2).elim
      exact no_pad hx (dry (hh (reached.mpr hm))).1 (mem_inter.mp ha).2
  unfold rare at hl
  rw [sure p _ (fun A _ => hn A)] at hl
  exact he.not_ge hl

theorem midpoint (hd : 1 ≤ d) (hn : 1 ≤ n) (hw : n^d ≤ #W)
    (hc : chamber T W U r) (h : plentiful d p e r) (he : 0 < e) (he' : e < 1)
    (hs : 4*d*((#D + #(rest T W U ∩ nearSet W))*quota d r) < n^(d-1)) :
    ∃ B ⊆ T \ W, Disjoint B D ∧ #B ≤ quota d r ∧ linked B ∧
      rare T p e (left W U B) ∧ rare T p e (right (rest T W U) U B) := by
  let K := rest T W U
  let X := D ∪ (K ∩ nearSet W)
  let Y := padded X (r+2)
  obtain ⟨V,hv,hu,ht⟩ := hc.2.2
  have hy : 4*d*#Y < n^(d-1) := lt_of_le_of_lt (Nat.mul_le_mul_left _
    ((padding X (r+2)).trans (Nat.mul_le_mul_right _ (card_union_le _ _)))) hs
  obtain ⟨z,hz,hz'⟩ := escape hd hn hw hy V
  by_contra! no
  have aux (x) (hx : x ∈ reach (V \ Y) W) :
      x ∈ V ∧ (x ∉ W → rare T p e (left W U (island W x r))) := by
    rw [reached] at hx
    induction hx with
    | start hm => exact ⟨hv hm,fun hh => (hh hm).elim⟩
    | @move a b _ ha hab ih =>
      by_cases hb : b ∈ W
      · exact ⟨hv hb,fun h => (h hb).elim⟩
      have widen {i} (hi : i ∈ box b (r+1)) : i ∈ box a (r+2) :=
        box_mem.mpr (concat (box_mem.mp hi) (near_step hab) (by omega))
      have safe {i} (hi : i ∈ box b (r+1)) : i ∉ X :=
        no_pad (mem_sdiff.mp ha).2 (widen hi)
      have ok {i} (hi : i ∈ box b (r+1)) : i ∈ T :=
        ht (mem_biUnion.mpr ⟨a,ih.1,widen hi⟩)
      have sub : box b r ⊆ box b (r+1) := fun _ hi =>
        box_mem.mpr fun j => (box_mem.mp hi j).trans (by omega)
      have hr : rare T p e (left W U (island W b r)) := by
        rcases dichotomy hc he (h b) hb (fun _ hi => ok (sub hi))
          (disjoint_left.mpr fun _ hi hj => safe (sub hi) (mem_union_right _ hj)) with hl|hl
        · exact hl
        let B := island W b (r+1)
        have hB : B ⊆ T \ W := fun _ hi => mem_sdiff.mpr ⟨ok (dry hi).1,(dry hi).2⟩
        have hD : Disjoint B D :=
          disjoint_left.mpr fun _ hi hj => safe (dry hi).1 (mem_union_left _ hj)
        have hv' : #B ≤ quota d r := (card_le_card (show B ⊆ box b (r+1) from
          fun _ hi => (dry hi).1)).trans ((volume b _).le.trans (Nat.pow_le_pow_left (by omega) _))
        have hl' : rare T p e (left W U B) := by
          by_cases hw' : a ∈ W
          · have hn' : b ∈ nearSet W := adjacent.mpr ⟨a,hw',hab⟩
            have hi := box_mem.mpr (selfIn b (r+1))
            have hbu : b ∈ U := by
              by_contra hn''
              exact safe hi (mem_union_right _ (mem_inter.mpr
                ⟨resting.mpr ⟨ok hi,hb,hn''⟩,hn'⟩))
            unfold rare
            rw [comp,sure p _ (fun _ _ => ⟨_,start (local_island hb),hbu,hn'⟩)]
            linarith
          exact rare_grow (ih.2 hw') fun _ => left_mono (Subset.refl _)
            (island_larger (near_step (rev hab)) le_rfl hb (Or.inr (rev hab)))
        have hr' : rare T p e (right K U B) := rare_grow hl fun _ => right_mono (Subset.refl _)
          (island_larger (selfIn b 1) le_rfl hb (Or.inl rfl))
        exact (no B hB hD hv' (connected _ _ _) hl' hr').elim
      refine ⟨hu ?_,fun _ => hr⟩
      by_contra hn'
      exact outside he' (fun hm => hn' (mem_biUnion.mpr (by
        obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hm;exact ⟨i,hi,box_mem.mpr (fun j => (box_mem.mp hj j).trans (by omega))⟩))) hr
  exact hz' (aux z hz).1


end
end Shore
#print axioms Shore.midpoint
