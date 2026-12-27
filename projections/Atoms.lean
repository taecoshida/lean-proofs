import Reflection
/-! Trace-one projections yield half turns in Γ. -/
open Matrix
open scoped Classical
namespace KSProbe.Proj
noncomputable section
variable {P Q : M}

def turn (p : Good P) (h : P.trace = 1) : SO3 :=
  ⟨R P, by
    rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
    refine ⟨?_,det_unit p h⟩
    change R P * (R P)ᵀ = 1
    rw [show (R P)ᵀ = R P by rw [R,transpose_sub,transpose_add,p.symm,transpose_one],
      squared p]⟩

theorem inside (p : Good P) (h : P.trace = 1) : turn p h ∈ Gam :=
  fun i j => Z6.sub_mem (Z6.add_mem (p.entries i j) (p.entries i j)) (good_one.entries i j)

theorem invol (p : Good P) (h : P.trace = 1) : IsInvol (turn p h) := by
  refine ⟨fun e => ?_,Subtype.ext (squared p)⟩
  have hh : R P = 1 := congrArg Subtype.val e
  have t := congrArg Matrix.trace hh
  rw [R,trace_sub,trace_add,h,tr_one] at t
  norm_num at t

theorem ortho_prod (e : P * Q = 0) : R P * R Q = R (1-(P+Q)) := by
  simp only [R,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,e]
  abel

def atom (f : SO3 → Bool) (A : M) : ℕ :=
  if a : Good A ∧ A.trace = 1 then (f (turn a.1 a.2)).toNat else 0

theorem atom_val (f : SO3 → Bool) (p : Good P) (t : P.trace = 1) :
    atom f P = (f (turn p t)).toNat := by
  unfold atom
  rw [dite_eq_left (show Good P ∧ P.trace = 1 from ⟨p,t⟩)]

theorem small (f : SO3 → Bool) (A : M) : atom f A ≤ 1 := by
  unfold atom
  split
  · exact Bool.toNat_le _
  · decide

theorem three {f : SO3 → Bool} (hf : IsKS Gam f)
    (p : Good P) (q : Good Q) (e : P*Q = 0) (s : P.trace = 1) (t : Q.trace = 1) :
    atom f P + atom f Q + atom f (1-(P+Q)) = 1 := by
  have u : (1-(P+Q)).trace = 1 := by rw [trace_sub,trace_add,s,t,tr_one]; norm_num
  have mul : turn p s * turn q t = turn (p.join q e).flip u := Subtype.ext (ortho_prod e)
  have comm : turn p s * turn q t = turn q t * turn p s := by
    apply Subtype.ext
    change R P * R Q = R Q * R P
    rw [ortho_prod e,ortho_prod (p.reverse q e),add_comm P Q]
  have diff : turn p s ≠ turn q t := by
    intro eq
    apply (invol (p.join q e).flip u).1
    rw [← mul,← eq,(invol p s).2]
  rw [atom_val f p s,atom_val f q t,atom_val f (p.join q e).flip u,← mul]
  exact hf _ _ (inside p s) (inside q t) (invol p s) (invol q t) diff comm

end
end KSProbe.Proj
#print axioms KSProbe.Proj.three
