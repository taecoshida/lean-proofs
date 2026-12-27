import DeterminantDepth
open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section


variable {A : Mat}
theorem inc_val (ha : A.det ≠ 0) (i : Fin 4) :
    (A * D i).det.valuation = A.det.valuation + 1 := by
  rw [det_mul,mul_comm,← det_mul,lowers i _ ha]

theorem next_full (ha : A.det ≠ 0) (i : Fin 4) : (A * D i).det ≠ 0 := by
  rw [det_mul]; exact mul_ne_zero ha (full_D i)

def dest (A : Mat) (ha : A.det ≠ 0) (i : Fin 4) := vertex (A * D i) (next_full ha i)

theorem level_change (ha : A.det ≠ 0) (i : Fin 4) :
    (red.mapMatrix A * L i = 0 ∧ depth (dest A ha i) < A.det.valuation) ∨
    (red.mapMatrix A * L i ≠ 0 ∧ depth (dest A ha i) = A.det.valuation + 1) := by
  rw [← D_red,← map_mul]
  unfold dest
  by_cases hz : red.mapMatrix (A * D i) = 0
  · refine Or.inl ⟨hz,?_⟩
    obtain ⟨B,hb⟩ := factor3 hz
    have hc : (3:R) ≠ 0 := by norm_num
    have hB : B.det ≠ 0 := fun h => next_full ha i (by rw [hb,det_smul,h,mul_zero])
    have he := inc_val ha i
    rw [hb,scalar_val hc hB,show (3:R).valuation = 1 by simpa using (PadicInt.valuation_p (p:=3))] at he
    have hh : vertex (A * D i) (next_full ha i) = vertex B hB :=
      vertex_eq.mpr (by rw [hb]; exact Same.scalar hc _)
    rw [hh]
    have := depth_le hB
    omega
  exact Or.inr ⟨hz,(depth_primitive _ hz).trans (inc_val ha i)⟩

theorem prev (h : red.mapMatrix A ≠ 0) (hn : ¬ IsUnit A.det) :
    ∃ i, red.mapMatrix A * L i = 0 ∧ ∀ j, red.mapMatrix A * L j = 0 → j = i := by
  have hd : (red.mapMatrix A).det = 0 := by
    rw [← RingHom.map_det]
    exact not_ne_iff.mp (mt (unit_iff _).mpr hn)
  have key : ∀ a b c d : ZMod 3, a*d-b*c = 0 → !![a,b;c,d] ≠ (0 : M (ZMod 3)) →
      ∃ i, !![a,b;c,d] * L i = 0 ∧ ∀ j, !![a,b;c,d] * L j = 0 → j = i := by decide +kernel
  generalize red.mapMatrix A = B at hd h ⊢
  rw [det_fin_two] at hd
  have he : !![B 0 0,B 0 1;B 1 0,B 1 1] = B := by
    apply Matrix.ext; intro i j;fin_cases i <;> fin_cases j <;> rfl
  have hh := key _ _ _ _ hd
  rw [he] at hh
  exact hh h

theorem next_iff (ha : A.det ≠ 0) (h : red.mapMatrix A ≠ 0) (y : Vertex) :
    nextTo (vertex A ha) y ↔ ∃ i, y = dest A ha i := by
  constructor
  · obtain ⟨B,hb,rfl⟩ := rep y
    intro hn
    obtain ⟨i,hi⟩ := adjacent_factor hn
    exact ⟨i,vertex_eq.mpr hi⟩
  rintro ⟨i,rfl⟩
  refine ⟨fun he => ?_,A,A*D i,ha,next_full ha i,rfl,rfl,
    contains_iff.mpr ⟨-D i,?_⟩,contains_iff.mpr ⟨D i,rfl⟩⟩
  · have hh := depth_primitive ha h
    rw [he] at hh
    rcases level_change ha i with ⟨_,hl⟩|⟨_,hl⟩ <;> omega
  rw [mul_assoc,mul_neg,D_sq,neg_smul,neg_neg,mul_smul_comm,mul_one]

#print axioms prev
#print axioms next_iff
end
end KSProbe.BT.Independent
