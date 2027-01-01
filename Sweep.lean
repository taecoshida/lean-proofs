module
public import Multiples
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}

open Function
variable [DecidableEq I] (C : Matrix W U ℤ)

theorem sweep (A : J → Set U) (B : J → Set W) (p : J → ℕ)
    (v : Finset J → State (Reg I) U) [DecidableEq J]
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (step : ∀ S : Finset J, ∀ j ∉ S, Does C (v S) (v (insert j S)) (A j) (B j) (p j))
    (T : Finset J) :
    Does C (v ∅) (v T) (⋃ j ∈ T, A j) (⋃ j ∈ T, B j) (∑ j ∈ T, p j) := by
  induction T using Finset.induction_on with
  | empty => simpa using skip C (v ∅)
  | @insert j T hj ih =>
    have d : Disjoint (⋃ i ∈ T, A i) (A j) := by
      simp only [Set.disjoint_iUnion_left]
      exact fun i hi => dis _ _ (by rintro rfl; contradiction)
    rw [sum_insert hj,add_comm,Finset.set_biUnion_insert,Finset.set_biUnion_insert,
      Set.union_comm (A j),Set.union_comm (B j)]
    exact ih.thenDo (step T j hj) d

variable [Fintype I]
def price (n : I → ℕ) := ∑ i, (5 + 6 * Nat.log 2 (n i))

theorem scatter_all (v : I → U → ℤ) (s b : U → ℤ) (n : I → ℕ) :
    Pure C (bank v s b) (bank (fun i => v i + n i • s) s b) (price n) := by
  let x := fun (S : Finset I) i => if i ∈ S then v i + n i • s else v i
  have step (S : Finset I) (i) (hi : i ∉ S) :
      Pure C (bank (x S) s b) (bank (x (insert i S)) s b) (5 + 6 * Nat.log 2 (n i)) := by
    have h : x (insert i S) = update (x S) i (x S i + n i • s) := by
      funext j
      by_cases e : j = i <;> simp [x,e,hi]
    rw [h]
    exact accumulate _ _ _ _ _ _
  have H := sweep C (fun _ => ∅) (fun _ => ∅) _ (fun S => bank (x S) s b)
    (by simp) step univ
  simpa [x,price,Pure] using H

theorem collect_all (v : I → U → ℤ) (s b : U → ℤ) (n : I → ℕ) :
    Pure C (bank v s b) (bank v s (b + ∑ i, n i • v i)) (price n) := by
  let x := fun S : Finset I => b + ∑ i ∈ S, n i • v i
  have step (S : Finset I) (i) (hi : i ∉ S) :
      Pure C (bank v s (x S)) (bank v s (x (insert i S))) (5 + 6 * Nat.log 2 (n i)) := by
    have h : x (insert i S) = x S + n i • v i := by unfold x;rw [sum_insert hi];abel
    rw [h]
    exact gather _ _ _ _ _ _
  have H := sweep C (fun _ => ∅) (fun _ => ∅) _ (fun S => bank v s (x S))
    (by simp) step univ
  simpa [x,price,Pure] using H

theorem input_all (f : I → U) (hf : Injective f) :
    Does C (0 : State (Reg I) U) (bank (fun i => basis (f i)) 0 0)
      (Set.range f) ∅ (Fintype.card I) := by
  let x := fun (S : Finset I) i => if i ∈ S then basis (f i) else 0
  have step (S : Finset I) (i) (hi : i ∉ S) :
      Does C (bank (x S) 0 0) (bank (x (insert i S)) 0 0) {f i} ∅ 1 := by
    have h : x (insert i S) = update (x S) i (basis (f i)) := by
      funext j;by_cases e : j = i <;> simp [x,e]
    rw [h]
    simpa only [set_line] using take C (bank (x S) 0 0) (line i) (f i)
  have H := sweep C (fun i => {f i}) (fun _ => ∅) (fun _ => 1)
    (fun S => bank (x S) 0 0) (fun i j hn => by simp [hf.ne hn]) step univ
  have he : (⋃ i ∈ (univ : Finset I), ({f i} : Set U)) = Set.range f := by
    ext y;simp [Set.mem_range,eq_comm]
  rw [he] at H
  have hz : x ∅ = 0 := by funext i; simp [x]
  rw [hz,empty] at H
  simpa [x] using H

theorem output_all (f : I → W) (v : I → U → ℤ) (h : ∀ i, v i = C (f i)) :
    Does C (bank v 0 0) 0 ∅ (Set.range f) (Fintype.card I) := by
  let x := fun (S : Finset I) i => if i ∈ S then 0 else v i
  have step (S : Finset I) (i) (hi : i ∉ S) :
      Does C (bank (x S) 0 0) (bank (x (insert i S)) 0 0) ∅ {f i} 1 := by
    have eq : x (insert i S) = update (x S) i 0 := by
      funext j;by_cases e : j = i <;> simp [x,e]
    rw [eq]
    simpa only [set_line] using give C (bank (x S) 0 0) (line i) (f i) (by simp [x,hi,h])
  have H := sweep C (fun _ => ∅) (fun i => {f i}) (fun _ => 1)
    (fun S => bank (x S) 0 0) (by simp) step univ
  have he : (⋃ i ∈ (univ : Finset I), ({f i} : Set W)) = Set.range f := by
    ext y;simp [Set.mem_range,eq_comm]
  rw [he] at H
  have hz : x univ = 0 := by funext i; simp [x]
  rw [hz,empty] at H
  simpa [x] using H
end Script
end Film
end
#print axioms Film.Script.sweep
