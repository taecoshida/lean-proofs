import SlotSigns
import DirectGlue

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
variable {R V : ℕ}

noncomputable def concreteData (row : RowMap m R V) (w : Fin V → ℤ) :
    GlueData (CAxes m R V) row w := ⟨rowRef row w,rowTensor,varBase,wireBase row⟩

theorem cdata_Fcomp (row : RowMap m R V) (w : Fin V → ℤ) (k : Fin R ⊕ Fin V) :
    (concreteData row w).Fcomp k = fComp row w k := by
  cases k <;> rfl

theorem cdata_Hcomp (row : RowMap m R V) (w : Fin V → ℤ) (e : Fin R × Fin (m+4)) :
    (concreteData row w).Hcomp e = hComp row w e := by
  funext x
  cases he : row e.1 e.2 with
  | none => simp [GlueData.Hcomp,concreteData,hComp,occValue,he]
  | some p => obtain ⟨v,b⟩ := p; simp [GlueData.Hcomp,concreteData,hComp,occValue,he]

theorem lines_const_mul {I A : Type*} [DecidableEq I] [CommRing A] (c : A)
    {f : Grid (m+4) I → A} (h : Lines f) : Lines (fun x => c * f x) := by
  intro j x
  simp only [← Finset.mul_sum,h j x,mul_zero]

theorem rowTensor_lines {S : Type} [CommRing S] (r : Fin R) (z : Fin (m+4) → S)
    (hz : (∑ j, z j) = 0) : Lines (rowTensor (V := V) r z) :=
  tensor_lines ((tile m).agen_lines S _ hz) (box_lines _ _ (r_ne r))

theorem varBase_lines {S : Type} [CommRing S] (v : Fin V) :
    Lines (varBase (m:=m) (R := R) (S := S) v) :=
  tensor_lines (by intro i x; simp only [coreQ,← Int.cast_sum,(tile m).bl i x,Int.cast_zero]) (box_lines _ _ (v_ne v))

theorem wireBaseAt_lines {S : Type} [CommRing S] (r : Fin R) (v : Fin V)
    (j : Fin (m+4)) (b : Bool) : Lines (wireBaseAt (S := S) r v j b) :=
  lines_const_mul _ (tensor_lines (by intro i x; simp only [coreP,← Int.cast_sum,(tile m).cl j i x,Int.cast_zero]) (box_lines _ _ (h_ne r v j _)))

theorem wireBase_lines {S : Type} [CommRing S] (row : RowMap m R V) (e : Fin R × Fin (m+4)) :
    Lines (wireBase (S := S) row e) := by
  rcases e with ⟨r,j⟩
  cases he : row r j with
  | none => intro i x; simp [wireBase,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    simpa only [wireBase,he] using wireBaseAt_lines (S:=S) r v j b

theorem concrete_F_lines (row : RowMap m R V) (w : Fin V → ℤ) (hl : RowLaws row w) :
    ∀ k, Lines ((concreteData row w).Fcomp k) := by
  intro k
  cases k with
  | inl r => exact rowTensor_lines r _ (hl r)
  | inr v => exact lines_const_mul _ (varBase_lines v)

theorem concrete_H_lines (row : RowMap m R V) (w : Fin V → ℤ) :
    ∀ e, Lines ((concreteData row w).Hcomp e) := by
  intro e
  exact lines_const_mul _ (wireBase_lines row e)

theorem mul_mag_one (x y : ℤ) (hy : y = 0 ∨ |y| = 1) :
    x*y = 0 ∨ |x*y| = |x| := by
  rcases hy with rfl | h
  · simp
  · right; rw [abs_mul,h,mul_one]

theorem varBase_abs (v : Fin V) (x : Grid (m+4) (CAxes m R V)) :
    varBase (S:=ℤ) v x = 0 ∨ |varBase (S:=ℤ) v x| = 1 := by
  have hq : coreQ (S:=ℤ) (left x) = 0 ∨ |coreQ (S:=ℤ) (left x)| = 1 := by simpa only [coreQ,Int.cast_id] using (tile m).bv (left x)
  have hb := box_abs (vlo (R:=R) v) (vhi v) (right x)
  rcases hq with hq|hq
  · simp [varBase,tensor,hq]
  · rcases hb with hb|hb
    · simp [varBase,tensor,varAddr,hb]
    · right
      simp [varBase,tensor,varAddr,abs_mul,hq,hb]

theorem wireBaseAt_abs (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool)
    (x : Grid (m+4) (CAxes m R V)) :
    wireBaseAt (S:=ℤ) r v j b x = 0 ∨ |wireBaseAt (S:=ℤ) r v j b x| = 1 := by
  have hp : coreP (S:=ℤ) j (left x) = 0 ∨ |coreP (S:=ℤ) j (left x)| = 1 := by simpa only [coreP,Int.cast_id] using (tile m).cv j (left x)
  have hb := box_abs (hlo r v j) (hhi r v j (route r v j b)) (right x)
  rcases hp with hp|hp
  · simp [wireBaseAt,tensor,hp]
  · rcases hb with hb|hb
    · simp [wireBaseAt,tensor,wireAddr,hb]
    · right
      simp [wireBaseAt,tensor,wireAddr,abs_mul,wireSign_abs,hp,hb]

theorem concrete_F_values (row : RowMap m R V) (w : Fin V → ℤ) :
    ∀ k x, (concreteData row w).Fcomp k x = 0 ∨
      ∃ v, |(concreteData row w).Fcomp k x| = |w v| := by
  intro k x
  cases k with
  | inr v =>
    change w v * varBase v x = 0 ∨ ∃ v', |w v * varBase v x| = |w v'|
    rcases mul_mag_one (w v) _ (varBase_abs v x) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨v,h⟩
  | inl r =>
    let a := rowEval (row r) w
    change gate a (left x) * rowAddr r (right x) = 0 ∨
      ∃ v, |gate a (left x) * rowAddr r (right x)| = |w v|
    have hs := mul_mag_one (gate a (left x)) _ (box_abs (rlo r) (rhi r) (right x))
    rcases hs with hs|hs
    · exact Or.inl hs
    · have hgates : gate a (left x) = 0 ∨ ∃ j, |gate a (left x)| = |a j| := by rw [gate_int]; exact (tile m).av _ _
      rcases hgates with hg|⟨j,hj⟩
      · left; rw [hg,zero_mul]
      · cases he : row r j with
        | none =>
          have h0 : a j = 0 := by simp [a,rowEval,he]
          left; rw [← abs_eq_zero]
          change |gate a (left x) * box (rlo r) (rhi r) (right x)| = 0
          rw [hs,hj,h0,abs_zero]
        | some p =>
          obtain ⟨v,b⟩ := p
          right; refine ⟨v, ?_⟩
          change |gate a (left x) * box (rlo r) (rhi r) (right x)| = |w v|
          rw [hs,hj]
          cases b <;> simp [a,rowEval,he]

theorem concrete_H_values (row : RowMap m R V) (w : Fin V → ℤ) :
    ∀ e x, (concreteData row w).Hcomp e x = 0 ∨
      ∃ v, |(concreteData row w).Hcomp e x| = |w v| := by
  rintro ⟨r,j⟩ x
  cases he : row r j with
  | none => left; simp [GlueData.Hcomp,concreteData,he]
  | some p =>
    obtain ⟨v,b⟩ := p
    have h : (concreteData row w).Hcomp (r,j) x =
        w v * wireBaseAt r v j b x := by simp [GlueData.Hcomp,concreteData,wireBase,he]
    rw [h]
    rcases mul_mag_one (w v) _ (wireBaseAt_abs r v j b x) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨v,h⟩

theorem concrete_attain (row : RowMap m R V) (w : Fin V → ℤ) :
    ∀ v, ∃ k x, |(concreteData row w).Fcomp k x| = |w v| := by
  intro v
  refine ⟨Sum.inr v,join (tile m).base (vlo v),?_⟩
  change |w v * varBase v (join (tile m).base (vlo v))| = |w v|
  simp [varBase,coreQ,varAddr,(tile m).bb]


#print axioms concrete_F_values
#print axioms concrete_H_values
#print axioms concrete_attain
end GQ.Direct
