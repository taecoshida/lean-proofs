import ThreeAdic
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


def D (i : Fin 4) : Mat := pure (diagZ i)
def L (i : Fin 4) : M (ZMod 3) := traceZero 1 (diagZ i 0) (diagZ i 1) (diagZ i 2)

theorem D_det (i : Fin 4) : (D i).det = 3 := by
  have h : ∀ i, diagZ i ⬝ᵥ diagZ i = 3 := by decide +kernel
  simp [D,pure_det,h]

theorem D_red (i : Fin 4) : red.mapMatrix (D i) = L i := by
  ext u v
  change red (D i u v) = _
  fin_cases u <;> fin_cases v <;> simp [L,D,pure,traceZero,beta_mod]

theorem rank_one (A : M (ZMod 3)) (h : A.det = 0) : ∃ i, L i * A = 0 := by
  have key : ∀ a b c d : ZMod 3, a*d-b*c = 0 →
      ∃ i, L i * !![a,b;c,d] = 0 := by decide +kernel
  rw [det_fin_two] at h
  obtain ⟨i,hi⟩ := key _ _ _ _ h
  have he : !![A 0 0,A 0 1;A 1 0,A 1 1] = A := by ext x y;fin_cases x <;> fin_cases y <;> rfl
  exact ⟨i,by rwa [he] at hi⟩

theorem divisible (A : Mat) (h : ¬IsUnit A.det) :
    ∃ i B, D i * A = (3:R) • B := by
  have hz : (red.mapMatrix A).det = 0 := by
    rw [← RingHom.map_det]
    exact not_ne_iff.mp (mt (unit_iff _).mpr h)
  obtain ⟨i,hi⟩ := rank_one _ hz
  rw [← D_red,← map_mul] at hi
  have hall : ∀ u v, ∃ t : R, (D i * A) u v = 3*t := fun u v =>
    (red_zero _).mp (congrArg (fun B : M (ZMod 3) => B u v) hi)
  choose b hb using hall
  exact ⟨i,Matrix.of b,Matrix.ext hb⟩

#print axioms rank_one
#print axioms divisible
end
end KSProbe.BT
