module
public import JointValue
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem lock_eq (i : I) : (lock i : F k h) = .inr (.inr (.inr (.inr (.inr (.inr i))))) := rfl

def sees (i : I) (t : F k h) (s : ℤ) := (∀ j, lock j ≠ t) ∧ permitted (unit t) ∧
  ∀ j, errors (unit t) j = if i = j then s else 0

theorem main_row (i : I) : permitted (unit (lock i : F k h)) ∧
    ∀ j, errors (unit (lock i : F k h)) j = 0 := by
  simp [permitted,unit,lock_eq,bridge,digit,extra,errors,perturb,run,ear,fan]

theorem ordinary (i : I) (t : Route k h) : sees i (run i t) (-1) := by
  refine ⟨fun j => by simp [lock_eq,run],by simp [permitted,bridge,digit,extra,run,unit],?_⟩
  intro j
  by_cases e : i = j <;> simp [errors,perturb,run,ear,fan,unit,digit,extra,e]

theorem center (i r : I) : sees i (fan i r : F k h) (-1) := by
  refine ⟨fun j => by simp [lock_eq,fan],by simp [permitted,bridge,digit,extra,fan,unit],?_⟩
  intro j
  by_cases e : i = j <;> simp [errors,perturb,run,ear,fan,unit,digit,extra,e]

theorem hub (i r : I) : sees i (ear i r : F k h) (-1) := by
  refine ⟨fun j => by simp [lock_eq,ear],by simp [permitted,bridge,digit,extra,ear,unit],?_⟩
  intro j
  by_cases e : i = j <;> simp [errors,perturb,run,ear,fan,unit,digit,extra,e]

theorem private_ab (t : D k) : sees t.1 (digit (h:=h) t 5) (-1) := by
  refine ⟨fun j => by simp [lock_eq,digit],?_,?_⟩
  · refine ⟨by simp [unit,bridge,digit],?_,by simp [unit,extra,digit]⟩
    intro a b hn _
    simp [unit,digit,Ne.symm hn]
  intro j
  unfold errors
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · by_cases e : t.1 = j <;> simp [perturb,run,ear,fan,unit,digit,extra,e]
  intro a _ ha
  simp [perturb,digit,extra,unit,Ne.symm ha]

theorem root (t : D k) : sees t.1 (digit (h:=h) t 8) 1 := by
  refine ⟨fun j => by simp [lock_eq,digit],?_,?_⟩
  · refine ⟨by simp [unit,bridge,digit],?_,by simp [unit,extra,digit]⟩
    intro a b _ hn
    simp [unit,digit,Ne.symm hn]
  intro j
  unfold errors
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · by_cases e : t.1 = j <;> simp [perturb,run,ear,fan,unit,digit,extra,e]
  intro a _ ha
  simp [perturb,digit,extra,unit,Ne.symm ha]

theorem foreign_ab (t : D k) (i : I) (hi : t.1 ≠ i) :
    sees i (extra (h:=h) (t,i,false) 2) 1 := by
  refine ⟨fun j => by simp [lock_eq,extra],?_,?_⟩
  · refine ⟨by simp [unit,bridge,extra],by simp [unit,digit,extra],?_⟩
    intro x r hn
    simp [unit,extra,Ne.symm hn]
  intro j
  unfold errors
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · by_cases e : i = j
    · subst j; simp [perturb,run,ear,fan,unit,extra,hi]
    simp [perturb,run,ear,fan,unit,digit,extra,e]
  intro a _ ha
  simp [perturb,digit,extra,unit,Ne.symm ha]
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.foreign_ab
