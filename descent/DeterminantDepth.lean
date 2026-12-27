import Intermediate
open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section


variable {A B : Mat}

theorem unit_val {a : R} (h : IsUnit a) : a.valuation = 0 := by
  obtain ⟨u,rfl⟩ := h
  have he := PadicInt.valuation_mul u.ne_zero (u⁻¹).ne_zero
  rw [Units.mul_inv,PadicInt.valuation_one] at he
  omega

theorem scalar_val {a : R} (ha : a ≠ 0) (h : A.det ≠ 0) :
    (a • A).det.valuation = 2*a.valuation + A.det.valuation := by
  rw [det_smul,Fintype.card_fin,PadicInt.valuation_mul (pow_ne_zero _ ha) h,PadicInt.valuation_pow]

theorem factor3 (h : red.mapMatrix A = 0) : ∃ B : Mat, A = (3:R) • B := by
  have hh (i j : Fin 2) : ∃ t, A i j = 3*t :=
    (red_zero _).mp (congrArg (fun M : M (ZMod 3) => M i j) h)
  choose f hf using hh
  exact ⟨Matrix.of f,Matrix.ext hf⟩

theorem exists_val (x : Vertex) :
    ∃ n : ℕ, ∃ (A : Mat) (ha : A.det ≠ 0), x = vertex A ha ∧ n = A.det.valuation := by
  obtain ⟨A,ha,rfl⟩ := rep x
  exact ⟨_,A,ha,rfl,rfl⟩

def depth (x : Vertex) := Nat.find (exists_val x)

theorem depth_le (ha : A.det ≠ 0) : depth (vertex A ha) ≤ A.det.valuation :=
  Nat.find_min' (exists_val (vertex A ha)) ⟨A,ha,rfl,rfl⟩

theorem normalized (x : Vertex) : ∃ (A : Mat) (ha : A.det ≠ 0),
    x = vertex A ha ∧ depth x = A.det.valuation ∧ red.mapMatrix A ≠ 0 := by
  obtain ⟨A,ha,hx,he⟩ := Nat.find_spec (exists_val x)
  refine ⟨A,ha,hx,he,fun hz => ?_⟩
  obtain ⟨B,rfl⟩ := factor3 hz
  have hc : (3:R) ≠ 0 := by norm_num
  have hb : B.det ≠ 0 := fun e => ha (by rw [det_smul,e,mul_zero])
  have hx' : x = vertex B hb := hx.trans (vertex_eq.mpr (Same.scalar hc B))
  change depth x = _ at he
  rw [hx',scalar_val hc hb,show (3:R).valuation = 1 by simpa using (PadicInt.valuation_p (p:=3))] at he
  have := depth_le hb
  omega

theorem val_le (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : red.mapMatrix A ≠ 0) (hs : Same A B) : A.det.valuation ≤ B.det.valuation := by
  obtain ⟨s,t,U,hs,ht,hu,he⟩ := hs
  obtain ⟨i,j,hij⟩ : ∃ i j, IsUnit (A i j) := by
    by_contra! h'
    refine h (Matrix.ext fun i j => ?_)
    exact not_ne_iff.mp (mt (unit_iff _).mpr (h' i j))
  have hst : t.valuation ≤ s.valuation := by
    have hf : s * A i j = t * (B*U) i j := congrArg (fun M : Mat => M i j) he
    have hn : (B*U) i j ≠ 0 := fun hz => mul_ne_zero hs hij.ne_zero (by rw [hf,hz,mul_zero])
    have hh := congrArg PadicInt.valuation hf
    rw [PadicInt.valuation_mul hs hij.ne_zero,unit_val hij,PadicInt.valuation_mul ht hn] at hh
    omega
  have hv := congrArg (fun M : Mat => M.det.valuation) he
  have hh : (B*U).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hb hu.ne_zero
  rw [scalar_val hs ha,scalar_val ht hh,det_mul,PadicInt.valuation_mul hb hu.ne_zero,
    unit_val hu] at hv
  omega

theorem depth_primitive (ha : A.det ≠ 0) (h : red.mapMatrix A ≠ 0) :
    depth (vertex A ha) = A.det.valuation := by
  obtain ⟨B,hb,hx,he,_⟩ := normalized (vertex A ha)
  exact (depth_le ha).antisymm (he.symm ▸ val_le ha hb h (vertex_eq.mp hx))

#print axioms normalized
#print axioms depth_primitive
end
end KSProbe.BT.Independent
