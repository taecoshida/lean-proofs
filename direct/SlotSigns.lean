import ShortCircuit

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
variable {R V : ℕ}

theorem sigma_sq (b : Bool) : sigma b * sigma b = 1 := by cases b <;> decide
theorem sigma_ne (b : Bool) : sigma b ≠ 0 := by cases b <;> decide

theorem rmeet_sign_ne (r : Fin R) (v : Fin V) (j : Fin (m+4)) :
    (rowAddr r (rmeet r v j) : ℤ) ≠ 0 :=
  box_ne_zero_iff.mpr (rmeet_r r v j)

theorem vmeet_sign_ne (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    (varAddr v (vmeet r v j b) : ℤ) ≠ 0 :=
  box_ne_zero_iff.mpr (vmeet_v r v j b)


theorem wireSign_abs (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    |wireSign r v j b| = 1 := by
  have h := (box_abs (rlo r) (rhi r) (rmeet r v j)).resolve_left (rmeet_sign_ne r v j)
  change |rowAddr r (rmeet r v j)| = 1 at h
  cases b <;> simp [wireSign, sigma, abs_mul, (tile m).sv, h]

theorem wireSign_ne (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    wireSign r v j b ≠ 0 := abs_ne (wireSign_abs r v j b)

theorem sign_square {a : ℤ} (h : |a| = 1) : a * a = 1 := by
  rw [← sq,← sq_abs,h,one_pow]
  
theorem route_match (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    wireSign r v j b * coreP j (qprobe j) =
    coreQ (qprobe j) * varAddr v (vmeet r v j (route r v j b)) := by
  let l : ℤ := wireSign r v j b * coreP j (qprobe j)
  let t : ℤ := coreQ (qprobe j) * varAddr v (vmeet r v j false)
  have hp : (coreP j (qprobe j) : ℤ) * coreP j (qprobe j) = 1 :=
    sign_square (coreP_abs j)
  have hq : (coreQ (qprobe j) : ℤ) * coreQ (qprobe j) = 1 :=
    sign_square (coreQ_abs j)
  have hv : (varAddr v (vmeet r v j false) : ℤ) * varAddr v (vmeet r v j false) = 1 :=
    box_mul_box (vmeet_sign_ne r v j false)
  have hl : l ^ 2 = 1 := by
    calc
      l^2 = (wireSign r v j b * wireSign r v j b) * (coreP j (qprobe j) * coreP j (qprobe j)) := by dsimp [l]; ring
      _ = 1 := by rw [sign_square (wireSign_abs r v j b), hp, mul_one]
  have ht : t ^ 2 = 1 := by
    calc
      t^2 = (coreQ (qprobe j) * coreQ (qprobe j)) * (varAddr v (vmeet r v j false) * varAddr v (vmeet r v j false)) := by dsimp [t]; ring
      _ = 1 := by rw [hq,hv,mul_one]
  by_cases h : l = t
  · have hr : route r v j b = false := by unfold route; exact ite_eq_left h
    rw [hr]
    exact h
  · have hr : route r v j b = true := by unfold route; exact ite_eq_right h
    have hneg : l = -t := by
      rcases sq_eq_one_iff.mp hl with hl'|hl' <;> rcases sq_eq_one_iff.mp ht with ht'|ht' <;> omega
    rw [hr]
    change l = coreQ (qprobe j) * box (vlo v) (vhi v) (vmeet r v j true)
    rw [vmeet_flip,mul_neg]
    exact hneg


#print axioms route_match
end GQ.Direct
