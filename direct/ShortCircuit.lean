import DirectTensor
import AddressSigns

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
open scoped BigOperators

abbrev CAxes (m R V : ℕ) := Sum (Fin 4) (Addr m R V)
abbrev RowMap (m R V : ℕ) := Fin R → Fin (m+4) → Option (Fin V × Bool)

variable {R V : ℕ} {S : Type} [CommRing S]


noncomputable abbrev tile (m : ℕ) := concreteFullTile (q := m+4) (by omega)
noncomputable def gate (z : Fin (m+4) → S) := (tile m).Agen S z
noncomputable def coreQ (x : Cell (m+4)) : S := ((tile m).B x : S)
noncomputable def coreP (j : Fin (m+4)) (x : Cell (m+4)) : S := ((tile m).C j x : S)
noncomputable def probe (j : Fin (m+4)) := (tile m).p j
noncomputable def qprobe (j : Fin (m+4)) := (tile m).t j

theorem gate_probe (z : Fin (m+4) → S) (j : Fin (m+4)) :
    gate z (probe j) = ((tile m).s j : S) * z j := (tile m).agen_port _ _ _

theorem gate_int (z : Fin (m+4) → ℤ) : gate z = (tile m).A z := (tile m).aint _

theorem coreP_at (j : Fin (m+4)) : (coreP j (probe j) : ℤ) = 1 := by
  simpa only [coreP,probe,Int.cast_id] using (tile m).atC j

theorem coreP_abs (j : Fin (m+4)) : |(coreP j (qprobe j) : ℤ)| = 1 := by
  simpa only [coreP,qprobe,Int.cast_id] using (tile m).ct j

theorem coreQ_abs (j : Fin (m+4)) : |(coreQ (qprobe j) : ℤ)| = 1 := by
  simp only [coreQ,qprobe,Int.cast_id,(tile m).atB,abs_mul,(tile m).ct,(tile m).uv,one_mul]

theorem abs_ne {a : ℤ} (h : |a| = 1) : a ≠ 0 := by
  rw [← abs_ne_zero,h]; exact one_ne_zero

noncomputable def rowAddr (r : Fin R) : Grid (m+4) (Addr m R V) → S := box (rlo r) (rhi r)
noncomputable def varAddr (v : Fin V) : Grid (m+4) (Addr m R V) → S := box (vlo v) (vhi v)
noncomputable def wireAddr (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    Grid (m+4) (Addr m R V) → S := box (hlo r v j) (hhi r v j b)

def sigma (b : Bool) : ℤ := if b then 1 else -1

noncomputable def wireSign (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) : ℤ :=
  (tile m).s j * sigma b * rowAddr r (rmeet r v j)

noncomputable def route (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) : Bool :=
  if wireSign r v j b * coreP j (qprobe j) =
      coreQ (qprobe j) * varAddr v (vmeet r v j false) then false else true

noncomputable def rowTensor (r : Fin R) (z : Fin (m+4) → S) : Grid (m+4) (CAxes m R V) → S :=
  tensor (gate z) (rowAddr r)
noncomputable def varBase (v : Fin V) : Grid (m+4) (CAxes m R V) → S :=
  tensor coreQ (varAddr v)

noncomputable def wireBaseAt (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    Grid (m+4) (CAxes m R V) → S :=
  fun x => (wireSign r v j b : S) *
    tensor (coreP j) (wireAddr r v j (route r v j b)) x

noncomputable def wireBase (row : RowMap m R V) (e : Fin R × Fin (m+4)) :
    Grid (m+4) (CAxes m R V) → S :=
  match row e.1 e.2 with
  | none => 0
  | some (v,b) => wireBaseAt e.1 v e.2 b

noncomputable def occValue (row : RowMap m R V) (w : Fin V → S) (e : Fin R × Fin (m+4)) : S :=
  match row e.1 e.2 with
  | none => 0
  | some (v,_) => w v

noncomputable def rowRef (row : RowMap m R V) (w : Fin V → S) (r : Fin R) :
    Grid (m+4) (CAxes m R V) → S := rowTensor r (rowEval (row r) w)
noncomputable def fComp (row : RowMap m R V) (w : Fin V → S) (k : Fin R ⊕ Fin V) :
    Grid (m+4) (CAxes m R V) → S :=
  match k with
  | .inl r => rowRef row w r
  | .inr v => fun x => w v * varBase v x
noncomputable def hComp (row : RowMap m R V) (w : Fin V → S) (e : Fin R × Fin (m+4)) :
    Grid (m+4) (CAxes m R V) → S := fun x => occValue row w e * wireBase row e x
end GQ.Direct
