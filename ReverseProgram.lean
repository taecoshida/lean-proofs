module
public import ForwardProgram
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open SingleSlot
variable (b : Fin k → Fin l → ℕ) (a : Fin k → K l → I → ℕ)
variable [DecidableEq I] [Fintype I]

local notation "M" => (matrix b a)ᵀ

theorem clear_all (C : Matrix W U ℤ) (v : I → U → ℤ) :
    Pure C (bank v 0 0) 0 (Fintype.card I) := by
  let x := fun (S : Finset I) i => if i ∈ S then 0 else v i
  have step (S : Finset I) (i) (_hi : i ∉ S) :
      Pure C (bank (x S) 0 0) (bank (x (insert i S)) 0 0) 1 := by
    have eq : x (insert i S) = Function.update (x S) i 0 := by
      funext j;by_cases e : j = i <;> simp [x,e]
    rw [eq]
    simpa only [set_line] using clear C (bank (x S) 0 0) (line i)
  have H := sweep C (fun _ => ∅) (fun _ => ∅) (fun _ => 1)
    (fun S => bank (x S) 0 0) (by simp) step univ
  have hz : x univ = 0 := by funext i; simp [x]
  rw [hz,empty] at H
  simpa [x,Pure] using H

def initial (I : Type) (l : ℕ) (j : Fin k) := fun i : I => basis (out l j i)

omit [Fintype I] in
theorem begin_row (v : I → Labels k l I → ℤ) (j : Fin k) (t : K l) :
    Does M (bank v 0 0) (bank v 0 (permanentValue b I j t)) (marked I j t) ∅
      (3 + costB b j t) := by
  cases t using Fin.cases with
  | zero =>
    rw [mark_zero]
    simp only [permanentValue,Fin.cases_zero]
    exact (skip _ _).pad (by omega)
  | succ r =>
    have h := Script.take M (bank v 0 0) source (pin I j r)
    rw [set_source] at h
    have h' := h.before (prepare M v _ (b j r))
    have he := h'.before (clear M _ source)
    rw [set_source] at he
    rw [mark_next]
    exact he.pad (by simp [costB]; omega)

theorem reverse_row (j : Fin k) (t : K l) :
    let v := initial I l j
    Does M (bank v 0 0) (bank v 0 0) (marked I j t) {(j,t)} (costRow b a j t) := by
  intro v
  have h := (begin_row b a v j t).before (collect_all M v _ _ (a j t))
  have e := give M (bank v 0 (permanentValue b I j t + ∑ i, a j t i • v i)) sumReg
    (j,t) (opposite b a j t)
  rw [set_sum] at e
  have h' := h.thenDo e (by simp)
  rw [Set.union_empty,Set.empty_union] at h'
  exact h'.pad (by unfold costRow;omega)

theorem reverse_slot (j : Fin k) :
    Does M (0 : State (Reg I) (Labels k l I)) 0 (labels I j l) (addrs j l) (costSlot b a j) := by
  let v := initial I l j
  have dis (i r : K l) (hi : i ≠ r) : Disjoint (marked I j i) (marked I j r) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl,h₁⟩ ⟨w,hw,h₂⟩
    obtain rfl := (Prod.mk.inj (Sum.inl.inj hw)).2
    exact hi (h₁.symm.trans h₂)
  have h := sweep M (marked I j) (fun t => {(j,t)}) (costRow b a j)
    (fun _ => bank v 0 0) dis (fun _ t _ => reverse_row b a j t) univ
  rw [marked_all,addr_all] at h
  have hi := input_all M (out (I:=I) l j) (by
    intro i r he;exact (Prod.mk.inj (Sum.inr.inj he)).2)
  have hd : Disjoint (Set.range (out (I:=I) l j)) (permanent I j l) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r,rfl⟩ ⟨p,hp⟩
    contradiction
  have hh := (hi.thenDo h hd).before (clear_all M v)
  rw [Set.empty_union,Set.union_comm] at hh
  exact hh.pad (by unfold costSlot;omega)

theorem backward (hn : cost b a ≤ n) :
    ∃ o : Fin n → Op (Reg I), Nonempty (History o M) := by
  have h := sweep M (fun j => labels I j l) (fun j => addrs j l) (costSlot b a)
    (fun _ => (0 : State (Reg I) (Labels k l I))) label_dis
    (fun _ j _ => reverse_slot b a j) univ
  rw [addr_union,label_union] at h
  exact history (h.pad hn)
end Script
end Film
end
#print axioms Film.Script.backward
