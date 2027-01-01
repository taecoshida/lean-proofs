module
public import ArrayData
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

local notation "M" => matrix b a

omit [Fintype I] in
theorem emit (v : I → Addr k l → ℤ) (j : Fin k) (t : K l) :
    Does M (bank v (basis (j,t)) 0) (bank v (basis (j,t)) 0) ∅ (marked I j t)
      (2 + costB b j t) := by
  cases t using Fin.cases with
  | zero =>
    rw [mark_zero]
    exact (skip _ _).pad (by omega)
  | succ r =>
    have h := prepare M v (basis (j,r.succ)) (b j r)
    have hh := give M (bank v (basis (j,r.succ)) (b j r • basis (j,r.succ))) sumReg
      (pin I j r) rfl
    rw [set_sum] at hh
    rw [mark_next]
    exact (Does.after h hh).pad (by simp [costB])

theorem direct_row (v : I → Addr k l → ℤ) (j : Fin k) (t : K l) :
    Does M (bank v 0 0) (bank (fun i => v i + a j t i • basis (j,t)) 0 0)
      {(j,t)} (marked I j t) (costRow b a j t) := by
  have h := Script.take M (bank v 0 0) source (j,t)
  rw [set_source] at h
  have h₁ := h.thenDo (emit b a v j t) (by simp)
  rw [Set.union_empty,Set.empty_union] at h₁
  have h₂ := h₁.before (scatter_all M v _ 0 (a j t))
  have h₃ := h₂.before (clear M _ source)
  rw [set_source] at h₃
  exact h₃.pad (by unfold costRow;omega)

theorem direct_slot (j : Fin k) :
    Does M (0 : State (Reg I) (Addr k l)) 0 (addrs j l) (labels I j l) (costSlot b a j) := by
  let v := fun (S : Finset (K l)) (i : I) => ∑ t ∈ S, a j t i • basis (j,t)
  have step (S : Finset (K l)) (t) (ht : t ∉ S) :
      Does M (bank (v S) 0 0) (bank (v (insert t S)) 0 0) {(j,t)} (marked I j t)
        (costRow b a j t) := by
    have h : v (insert t S) = fun i => v S i + a j t i • basis (j,t) := by
      funext i;unfold v;rw [sum_insert ht,add_comm]
    rw [h]
    exact direct_row _ _ _ _ _
  have h := sweep M (fun t => {(j,t)}) (marked I j) (costRow b a j)
    (fun S => bank (v S) 0 0) (fun i r hi => by simp [hi]) step univ
  have hz : v ∅ = 0 := by funext i;simp [v]
  rw [hz,empty,addr_all,marked_all] at h
  have ho := output_all M (out l j) (v univ) (fun _ => rfl)
  have h' := h.thenDo ho (by simp)
  rw [Set.union_empty] at h'
  exact h'.pad (by unfold costSlot;omega)

theorem direct (hn : cost b a ≤ n) :
    ∃ o : Fin n → Op (Reg I), Nonempty (History o M) := by
  have dis (i j : Fin k) (h : i ≠ j) : Disjoint (addrs i l) (addrs j l) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r,rfl⟩ ⟨t,ht⟩
    exact h (congrArg Prod.fst ht.symm)
  have h := sweep M (fun j => addrs j l) (fun j => labels I j l) (costSlot b a)
    (fun _ => (0 : State (Reg I) (Addr k l))) dis (fun _ j _ => direct_slot b a j) univ
  rw [addr_union,label_union] at h
  exact history (h.pad hn)
end Script
end Film
end
#print axioms Film.Script.direct
