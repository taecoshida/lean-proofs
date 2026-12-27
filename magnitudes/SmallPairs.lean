import Magnitude

/-! Kernel checks for the binary cube and the two exceptional pairs. -/
namespace HexMin
set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

theorem unitTable {n s T pH pm O}
    (hc : circOk 3 n T pm O = true)
    (hh : ((T.all fun a => decide (a.2.natAbs ≤ s ∧ 1 ≤ a.2.natAbs)) &&
      decide (pH.length = 3 ∧ pm.length = 3 ∧ (∀ a ∈ pH, a < n) ∧ (∀ a ∈ pm, a < n) ∧ 0 < (1:Nat) ∧ 1 ≤ s ∧
       (look T pH).natAbs = s ∧ (look T pm).natAbs = 1)) = true)
    (he : (T.all fun a => decide (a.2.natAbs = 1 ∨ a.2.natAbs = s)) = true) :
    ExactPair (tab 3 n T) 1 s := by
  obtain ⟨ha,hb⟩ := tab_maxmin s 1 pH pm hh
  refine ⟨tab_circuit hc,?_,ha,hb,?_⟩
  · intro d hd
    obtain ⟨x,_,hx⟩ := hb.1
    apply Nat.dvd_one.mp
    rw [← hx]; exact Int.natAbs_dvd_natAbs.mpr (hd x)
  · intro x hn
    change look T (key x) ≠ 0 at hn
    change (look T (key x)).natAbs = 1 ∨ (look T (key x)).natAbs = s
    clear hh hc ha hb
    induction T with
    | nil => exact absurd rfl hn
    | cons a r ih =>
      obtain ⟨k,v⟩ := a
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at he
      simp only [look] at hn ⊢
      split
      · exact he.1
      · rename_i h; rw [ite_eq_right h] at hn; exact ih he.2 hn

namespace Small2
def T : List (List Nat × Int) := [
  ([0,0,0],1),
  ([0,0,1],-1),
  ([0,1,0],-1),
  ([0,1,1],1),
  ([1,0,0],-1),
  ([1,0,1],1),
  ([1,1,0],1),
  ([1,1,1],-1)]
def O : List (Nat × List Nat) := [
  (2,[0,0,1]),
  (1,[0,1,0]),
  (1,[0,1,1]),
  (0,[1,0,0]),
  (0,[1,0,1]),
  (0,[1,1,0]),
  (0,[1,1,1])]
theorem witness : ExactPair (tab 3 2 T) 1 1 :=
  unitTable (pH:=[0,0,0]) (pm:=[0,0,0]) (O:=O) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Small2
namespace Small3
def T : List (List Nat × Int) := [
  ([1,2,2],-2),
  ([0,1,2],-1),
  ([0,2,1],-1),
  ([1,0,1],-1),
  ([1,1,0],-1),
  ([2,0,2],-1),
  ([2,1,1],-1),
  ([2,2,0],-1),
  ([0,1,1],1),
  ([0,2,2],1),
  ([1,0,2],1),
  ([1,1,2],1),
  ([1,2,0],1),
  ([1,2,1],1),
  ([2,0,1],1),
  ([2,1,0],1),
  ([2,2,2],1)]
def O : List (Nat × List Nat) := [
  (2,[0,1,2]),
  (1,[0,2,1]),
  (1,[0,2,2]),
  (0,[1,1,2]),
  (2,[1,1,0]),
  (1,[1,2,0]),
  (0,[1,2,1]),
  (1,[1,0,1]),
  (2,[1,0,2]),
  (1,[1,2,2]),
  (0,[2,0,1]),
  (0,[2,0,2]),
  (0,[2,1,0]),
  (0,[2,1,1]),
  (0,[2,2,0]),
  (0,[2,2,2])]
theorem witness : ExactPair (tab 3 3 T) 1 2 :=
  unitTable (pH:=[1,2,2]) (pm:=[0,1,1]) (O:=O) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Small3
namespace Small4
def T : List (List Nat × Int) := [
  ([0,0,0],3),
  ([0,0,1],-1),
  ([0,0,2],-1),
  ([0,0,3],-1),
  ([0,1,0],-3),
  ([0,1,1],3),
  ([0,2,1],-1),
  ([0,2,3],1),
  ([0,3,1],-1),
  ([0,3,2],1),
  ([1,0,0],-1),
  ([1,0,3],1),
  ([1,1,0],3),
  ([1,1,1],-1),
  ([1,1,2],-1),
  ([1,1,3],-1),
  ([1,2,0],-1),
  ([1,2,2],1),
  ([1,3,0],-1),
  ([1,3,1],1),
  ([2,0,0],-1),
  ([2,0,1],1),
  ([2,1,1],-1),
  ([2,1,3],1),
  ([2,3,0],1),
  ([2,3,3],-1),
  ([3,0,0],-1),
  ([3,0,2],1),
  ([3,1,1],-1),
  ([3,1,2],1),
  ([3,2,0],1),
  ([3,2,1],1),
  ([3,2,2],-1),
  ([3,2,3],-1),
  ([3,3,2],-1),
  ([3,3,3],1)]
def O : List (Nat × List Nat) := [
  (1,[0,0,3]),
  (2,[0,2,1]),
  (0,[1,0,3]),
  (2,[1,0,0]),
  (1,[1,1,3]),
  (0,[2,1,3]),
  (2,[2,1,1]),
  (1,[2,0,1]),
  (0,[0,0,1]),
  (2,[2,0,0]),
  (1,[2,3,0]),
  (0,[1,3,0]),
  (2,[1,3,1]),
  (0,[0,3,1]),
  (1,[0,1,1]),
  (2,[0,1,0]),
  (1,[0,0,0]),
  (2,[0,0,2]),
  (1,[0,3,2]),
  (0,[1,1,0]),
  (1,[1,1,1]),
  (2,[1,1,2]),
  (1,[1,2,0]),
  (1,[1,2,2]),
  (1,[2,3,3]),
  (0,[3,0,0]),
  (0,[3,0,2]),
  (0,[3,1,1]),
  (0,[3,1,2]),
  (0,[3,2,0]),
  (0,[3,2,1]),
  (0,[3,2,2]),
  (0,[3,2,3]),
  (0,[3,3,2]),
  (0,[3,3,3])]
theorem witness : ExactPair (tab 3 4 T) 1 3 :=
  unitTable (pH:=[0,0,0]) (pm:=[0,2,3]) (O:=O) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Small4
end HexMin
#print axioms HexMin.Small4.witness
