import ShortSpan
import SlotProbes
import SlotOverlap

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
variable {R V : ℕ}

theorem concrete_valid (row : RowMap m R V) (w : Fin V → ℤ)
    (hl : RowLaws row w) (hw : ∀ v, w v ≠ 0) :
    (concreteData row w).Valid := by
  constructor
  · exact concrete_F_lines row w hl
  · exact concrete_H_lines row w
  · intro k l hn
    rw [cdata_Fcomp, cdata_Fcomp]
    exact concrete_fsep k l hn
  · intro k l hn
    rw [cdata_Hcomp, cdata_Hcomp]
    exact concrete_hsep k l hn
  · intro k e x hf hh
    simp only [cdata_Fcomp,cdata_Hcomp] at *
    exact concrete_overlap k e x hf hh
  · exact concrete_F_values row w
  · exact concrete_H_values row w
  · exact concrete_attain row w
  · exact concrete_row_span row w
  · exact concrete_var_span row w
  · exact concrete_wire_span row w
  · exact concrete_scale row w
  · intro r j v b he
    simp only [cdata_Fcomp,cdata_Hcomp]
    exact concrete_probe row w hw r j v b he


theorem axes_card (m R V : ℕ) : Fintype.card (Option (CAxes m R V)) =
    10 + Nat.clog 2 (m+4) + Nat.clog 2 R + Nat.clog 2 V := by
  unfold CAxes
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, addr_card]
  omega

/-- One coordinate block per address, without a second encoding of the occurrences. -/
theorem direct_realization (row : RowMap m R V) (w : Fin V → ℤ)
    (hl : RowLaws row w) (hw : ∀ v, w v ≠ 0) (hp : Primitive w)
    (hk : ∀ z : Fin V → ℚ, RowLaws row z → ∃ k : ℚ, ∀ v, z v = k * (w v : ℚ)) :
    ∃ f : Grid (m+4) (Fin (10 + Nat.clog 2 (m+4) + Nat.clog 2 R + Nat.clog 2 V)) → ℤ,
      Lines f ∧ Circuit (fun x => (f x : ℚ)) ∧ Primitive f ∧ Magnitudes f w := by
  let e := Fintype.equivFinOfCardEq (axes_card m R V)
  let f := (concreteData row w).W
  obtain ⟨ha,hb,hc,hd⟩ := (concreteData row w).assemble (concrete_valid row w hl hw) hw hp hk
  refine ⟨fun x => f (x ∘ e), Rec.lines_reindex e ha, Rec.circuit_reindex e hb, ?_, ?_⟩
  · intro d h
    apply hc d
    intro y
    simpa [Function.comp_def,f] using h (y ∘ e.symm)
  · refine ⟨fun x => hd.1 _, fun v => ?_⟩
    obtain ⟨x,hx⟩ := hd.2 v
    exact ⟨x ∘ e.symm, by simpa [Function.comp_def,f] using hx⟩

open Rec

/-- Lemma 8 with the full list of magnitudes, including every intermediate term. -/
theorem lemma_eight {q : ℕ} (hq : 4 ≤ q) (n : ℕ) :
    ∃ f : Grid q (Fin (10 + Nat.clog 2 q + Nat.clog 2 (n+1) + Nat.clog 2 (n+2))) → ℤ,
      Profile ((r q : ℤ)*2^n) (((r q : ℤ)+1)*2^n) f ∧ Magnitudes f (w q n) := by
  obtain ⟨m,rfl⟩ : ∃ m, q = m+4 := ⟨q-4,by omega⟩
  obtain ⟨f,hl,hc,hp,hm⟩ := direct_realization (row (m+4) n) (w (m+4) n)
    (laws hq n) (fun v => (positive hq v).ne') (primitive _ _) (ker hq)
  refine ⟨f,⟨hl,hc,hp,?_,?_,?_⟩,hm⟩
  · obtain ⟨i,h⟩ := min_attained hq n
    obtain ⟨x,hx⟩ := hm.2 i
    exact ⟨x,hx.trans h⟩
  · obtain ⟨i,h⟩ := max_attained hq n
    obtain ⟨x,hx⟩ := hm.2 i
    exact ⟨x,hx.trans h⟩
  · intro x
    rcases hm.1 x with h|⟨i,hi⟩
    · exact Or.inl h
    · exact Or.inr (hi.symm ▸ abs_bounds hq i)

theorem direct_growth {q : ℕ} (hq : 4 ≤ q) (D k : ℕ) (hD : 11 + Nat.clog 2 q + 2*k ≤ D) :
    ∃ f : Grid q (Fin D) → ℤ,
      Profile ((r q : ℤ)*2^(2^k-1 : ℕ)) (((r q : ℤ)+1)*2^(2^k-1 : ℕ)) f := by
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  obtain ⟨f,hf,_⟩ := lemma_eight hq (2^k-1)
  apply pad_dimension (by omega) hf
  rw [Nat.sub_add_cancel h, show (2:ℕ)^k-1+2 = 2^k+1 by omega]
  have h₁ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (le_rfl : (2:ℕ)^k ≤ 2^k)
  have h₂ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    (show (2:ℕ)^k+1 ≤ 2^(k+1) by rw [pow_succ]; omega)
  omega

theorem direct_lower {q : ℕ} (hq : 4 ≤ q) (D k : ℕ) (hD : 11 + Nat.clog 2 q + 2*k ≤ D) :
    2^(2^k : ℕ) ≤ maxHeight q (critical q) D := by
  obtain ⟨f,hf⟩ := direct_growth hq D k hD
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have hat : Attains q (critical q) D ((r q+1)*2^(2^k-1 : ℕ)) := by
    refine ⟨(r q : ℤ)*2^(2^k-1 : ℕ), f, mul_pos (r_pos hq) (pow_pos (by decide) _), ?_, ?_⟩
    · unfold critical
      push_cast
      ring
    · push_cast
      exact hf
  refine le_trans ?_ (hat.le_max (by omega))
  have hp : 2 ≤ r q+1 := by unfold r; omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [← pow_succ', Nat.sub_add_cancel h]

#print axioms direct_realization
#print axioms lemma_eight
#print axioms direct_growth
#print axioms direct_lower
end GQ.Direct
