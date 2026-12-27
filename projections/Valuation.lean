import Atoms
/-! Binary and finite additivity on pairwise orthogonal projections. -/
namespace KSProbe.Proj
open Matrix Finset
noncomputable section
variable {P Q : M} (f : SO3 → Bool)

def color (A : M) : ℕ :=
  if A.trace = 1 then atom f A else if A.trace = 2 then 1 - atom f (1-A)
  else if A.trace = 3 then 1 else 0

theorem at_zero : color f 0 = 0 := by norm_num [color]
theorem at_one : color f 1 = 1 := by norm_num [color,tr_one,trace_one]
theorem bounded (A : M) : color f A ≤ 1 := by
  unfold color
  split
  · exact small _ _
  split
  · omega
  split <;> decide

theorem complement (p : Good P) : color f P + color f (1-P) = 1 := by
  rcases trace_cases p with h|h|h|h
  · subst P; rw [at_zero,sub_zero,at_one,zero_add]
  · subst P; rw [at_one,sub_self,at_zero,add_zero]
  · have ht : (1-P).trace = 2 := by rw [trace_sub,tr_one,h]; norm_num
    simp only [color,h,ht,ite_true,sub_sub_cancel]
    norm_num
    have := small f P
    omega
  · have ht : (1-P).trace = 1 := by rw [trace_sub,tr_one,h]; norm_num
    simp only [color,h,ht,ite_true]
    norm_num
    have := small f (1-P)
    omega

variable {f} (hf : IsKS Gam f)
include hf

theorem additive (p : Good P) (q : Good Q) (e : P*Q = 0) :
    color f (P+Q) = color f P + color f Q := by
  by_cases hp : P = 0
  · subst P; rw [at_zero,zero_add,zero_add]
  by_cases hq : Q = 0
  · subst Q; rw [at_zero,add_zero,add_zero]
  by_cases h : P+Q = 1
  · have hu : Q = 1-P := by rw [← h,add_sub_cancel_left]
    rw [h,at_one,hu,complement f p]
  have tp : P.trace ≥ 1 := by
    rcases (trace_cases p).resolve_left hp with u|u|u
    · rw [u,tr_one]; norm_num
    · exact u.ge
    · rw [u]; norm_num
  have tq : Q.trace ≥ 1 := by
    rcases (trace_cases q).resolve_left hq with u|u|u
    · rw [u,tr_one]; norm_num
    · exact u.ge
    · rw [u]; norm_num
  have ts : (P+Q).trace ≤ 2 := by
    rcases trace_cases (p.join q e) with u|u|u|u
    · rw [u,trace_zero]; norm_num
    · exact (h u).elim
    · rw [u]; norm_num
    · exact u.le
  rw [trace_add] at ts
  have a : P.trace = 1 := by linarith
  have b : Q.trace = 1 := by linarith
  have t : (P+Q).trace = 2 := by rw [trace_add,a,b]; norm_num
  have k := three hf p q e a b
  simp only [color,t,a,b,ite_true]
  norm_num
  omega

theorem finite_sum {ι : Type} (s : Finset ι) (A : ι → M) (h : ∀ i ∈ s, Good (A i))
    (o : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i * A j = 0) :
    Good (∑ i ∈ s, A i) ∧ color f (∑ i ∈ s, A i) = ∑ i ∈ s, color f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro good_zero (at_zero f)
  | @insert i s hi ih =>
    obtain ⟨g,u⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj k hk => o j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have p := h i (mem_insert_self _ _)
    have e : A i * (∑ j ∈ s, A j) = 0 := by
      rw [Matrix.mul_sum]
      exact sum_eq_zero (fun j hj => o i (mem_insert_self _ _) j
        (mem_insert_of_mem hj) (by rintro rfl; contradiction))
    rw [sum_insert hi,sum_insert hi]
    exact ⟨p.join g e,by rw [additive hf p g e,u]⟩
end
end KSProbe.Proj
#print axioms KSProbe.Proj.additive
#print axioms KSProbe.Proj.finite_sum
