import ShortValues

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
variable {R V : ℕ}
theorem rowTensor_span (r : Fin R) (u : Fin (m+4) → ℤ)
    (g : Grid (m+4) (CAxes m R V) → ℚ) (hl : Lines g) (hs : Supported (rowTensor r u) g) :
    ∃ z : Fin (m+4) → ℚ, Supported u z ∧ (∑ j, z j) = 0 ∧
      ∀ x, g x = rowTensor r z x := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span (gate u) (rlo r) (rhi r) (r_ne r) g hl hs
  rw [gate_int] at haS
  have hsum := ((tile m).aspan u a ha haS).1
  let z := fun j => ((tile m).s j : ℚ) * a ((tile m).p j)
  have hz : Supported u z := by
    intro j hj
    have h0 := haS _ (by rw [(tile m).atA,hj,mul_zero] : (tile m).A u ((tile m).p j) = 0)
    simp [z,h0]
  have he' := (tile m).agen_span u a ha haS z (by
    intro j
    have hp : ((tile m).s j : ℚ) * ((tile m).s j : ℚ) = 1 := by
      exact_mod_cast sign_square ((tile m).sv j)
    simp only [z,← mul_assoc,hp,one_mul])
  refine ⟨z,hz,hsum,?_⟩
  intro x
  rw [he,he']
  rfl

theorem concrete_row_span (row : RowMap m R V) (w : Fin V → ℤ)
    (r : Fin R) (g : Grid (m+4) (CAxes m R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).rowI r) g) :
    ∃ z : Fin (m+4) → ℚ, Supported (rowEval (row r) w) z ∧
      (∑ j, z j) = 0 ∧ ∀ x, g x = (concreteData row w).rowQ r z x :=
  rowTensor_span r _ g hl hs

theorem varBase_span_aux (v : Fin V) (g : Grid (m+4) (CAxes m R V) → ℚ)
    (hl : Lines g) (hs : Supported (varBase (S := ℤ) v) g) :
    ∃ y : ℚ, ∀ x, g x = y * (varBase v x : ℚ) := by
  obtain ⟨a,ha,haS,he⟩ := tensor_span (coreQ (S:=ℤ)) (vlo v) (vhi v) (v_ne v) g hl hs
  refine ⟨a (tile m).base,?_⟩
  intro x
  rw [he]
  change a (left x) * varAddr v (right x) = a (tile m).base * (coreQ (left x) * varAddr v (right x))
  change Supported (tile m).B a at haS
  rw [(tile m).bspan a ha haS]
  change a (tile m).base * coreQ (left x) * varAddr v (right x) = _
  rw [mul_assoc]

theorem concrete_var_span (row : RowMap m R V) (w : Fin V → ℤ)
    (v : Fin V) (g : Grid (m+4) (CAxes m R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).varB v) g) :
    ∃ y : ℚ, ∀ x, g x = y * ((concreteData row w).varB v x : ℚ) := by
  obtain ⟨y,hy⟩ := varBase_span_aux v g hl hs
  refine ⟨y,?_⟩
  intro x
  rw [hy]
  change y * (varBase (S:=ℚ) v x) = y * ((varBase (S:=ℤ) v x : ℤ) : ℚ)
  simp only [varBase,tensor,coreQ,varAddr,Int.cast_mul,Int.cast_id,rat_box]

theorem wireBase_span_aux (row : RowMap m R V) (e : Fin R × Fin (m+4))
    (g : Grid (m+4) (CAxes m R V) → ℚ) (hl : Lines g)
    (hs : Supported (wireBase (S:=ℤ) row e) g) :
    ∃ t : ℚ, ∀ x, g x = t * (wireBase row e x : ℚ) := by
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none =>
    refine ⟨0,?_⟩
    intro x
    rw [hs x (by simp [wireBase,he])]
    simp
  | some p =>
    obtain ⟨v,b⟩ := p
    have ht : Supported (tensor (coreP (S:=ℤ) j)
      (box (hlo r v j) (hhi r v j (route r v j b)))) g := by
      intro x hx
      apply hs
      simp [wireBase,he,wireBaseAt,wireAddr,hx]
    obtain ⟨a,ha,haS,heg⟩ := tensor_span (coreP (S:=ℤ) j) _ _ (h_ne r v j _) g hl ht
    refine ⟨a (probe j) / (wireSign r v j b : ℚ),?_⟩
    intro x
    rw [heg]
    have hn : (wireSign r v j b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (wireSign_ne r v j b)
    change a (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) / (wireSign r v j b : ℚ) * wireBase row (r,j) x
    change Supported ((tile m).C j) a at haS
    rw [(tile m).cspan j a ha haS]
    simp only [wireBase,he,wireBaseAt,tensor]
    change a (probe j) * coreP j (left x) * wireAddr r v j (route r v j b) (right x) =
      a (probe j) / (wireSign r v j b : ℚ) *
        ((wireSign r v j b : ℚ) * (coreP j (left x) * wireAddr r v j (route r v j b) (right x)))
    rw [← mul_assoc (a (probe j) / _) _, div_mul_cancel₀ _ hn, mul_assoc]

theorem concrete_wire_span (row : RowMap m R V) (w : Fin V → ℤ)
    (e : Fin R × Fin (m+4)) (g : Grid (m+4) (CAxes m R V) → ℚ) (hl : Lines g)
    (hs : Supported ((concreteData row w).wireB e) g) :
    ∃ t : ℚ, ∀ x, g x = t * ((concreteData row w).wireB e x : ℚ) := by
  obtain ⟨t,ht⟩ := wireBase_span_aux row e g hl hs
  refine ⟨t,?_⟩
  intro x
  rw [ht]
  change t * (wireBase (S:=ℚ) row e x) = t * ((wireBase (S:=ℤ) row e x : ℤ) : ℚ)
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none => simp [wireBase,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    simp [wireBase,he,wireBaseAt,tensor,coreP,wireAddr,rat_box]

theorem gate_scale (z : Fin (m+4) → ℤ) (k : ℚ) (x : Cell (m+4)) :
    gate (fun j => k * (z j : ℚ)) x = k * ((gate z x : ℤ) : ℚ) := by
  unfold gate
  rcases (tile m).agen_slot x with h|⟨j,e,_,h⟩
  · rw [h,h,Int.cast_zero,mul_zero]
  rw [h,h,Int.cast_id,Int.cast_mul]
  ring

theorem concrete_scale (row : RowMap m R V) (w : Fin V → ℤ)
    (r : Fin R) (k : ℚ) (x : Grid (m+4) (CAxes m R V)) :
    (concreteData row w).rowQ r (fun j => k * ((rowEval (row r) w j : ℤ) : ℚ)) x =
      k * ((concreteData row w).rowI r x : ℚ) := by
  simp only [concreteData,rowTensor,rowRef,tensor,gate_scale,rowAddr,Int.cast_mul,rat_box,mul_assoc]
#print axioms concrete_row_span
#print axioms concrete_var_span
#print axioms concrete_wire_span
#print axioms concrete_scale
end GQ.Direct
