module
public import GroupPowers
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]


variable {a b t u r : ℕ}
theorem append (hd : 1 ≤ d) (h : Has q d a (PowG G t)) (h' : Has q d b (PowG G u)) :
    Has q d (a+b) (PowG G (t+u)) := by
  let n : Bool → ℕ := fun i => if i then a else b
  let s : Bool → ℕ := fun i => if i then t else u
  let L : Level (a+b) a := ⟨univ.map (Fin.castAddEmb b),by simp⟩
  let U : Level (a+b) b := ⟨univ.map (Fin.natAddEmb a),by simp⟩
  let S : ∀ i, Level (a+b) (n i) := Bool.rec U L
  have hl : Disjoint L.val U.val := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨v,_,hv⟩ := mem_map.mp hi
    obtain ⟨w,_,hw⟩ := mem_map.mp hj
    have he := congrArg Fin.val (hv.trans hw.symm)
    change v.val = a+w.val at he
    omega
  have hs : Apart d S := by
    intro i j hij
    cases i <;> cases j
    · contradiction
    · change (U.val ∩ L.val).card < d
      rw [disjoint_iff_inter_eq_empty.mp hl.symm,card_empty]; exact hd
    · change (L.val ∩ U.val).card < d
      rw [disjoint_iff_inter_eq_empty.mp hl,card_empty]; exact hd
    contradiction
  have hh : ∀ i, Has q d (n i) (PowG G (s i)) := by
    intro i; cases i; exact h'; exact h
  have hw := glue_powers hs hh
  rw [Fintype.sum_bool] at hw
  exact hw

def vertices (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  cost q d (PowG G r)

variable (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G]

theorem feasible (q : Bool) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    d+1 ≤ vertices q d G r ∧ Has q d (vertices q d G r - 1) (PowG G r) ∧
      admits d (PowG G r) (vertices q d G r) := by
  have : NeZero r := ⟨by omega⟩
  exact at_cost q hd

def overhead (q : Bool) (d : ℕ) (G : Type) [AddCommGroup G] (u : ℕ) :=
  ∑ i ∈ range (u+1), vertices q d G i

theorem power_bound (hd : 2 ≤ d) (hu : 1 ≤ u) {P : Finset (Level m (vertices q d G u-1))}
    (hp : Separated d P) (hr : u < r) (hP : (r-1)/u ≤ P.card) :
    vertices q d G r ≤ m + overhead q d G u := by
  let a := (r-1)/u
  let t := (r-1)%u + 1
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hu).mpr (by simp; omega)
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : t ≤ u := Nat.mod_lt (r-1) hu
  have he : r = a*u+t := by
    unfold a t
    rw [← Nat.add_assoc,Nat.div_add_mod' (r-1) u]; omega
  obtain ⟨_,hk,_⟩ := feasible G q hd hu
  obtain ⟨hn,hs,_⟩ := feasible G q hd ht
  have hw := cost_le (show 1 ≤ d by omega)
    (append (by omega) (many hk hp ha hP) hs)
  have hh : vertices q d G t ≤ overhead q d G u :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (show t < u+1 by omega))
  change vertices q d G (a*u+t) ≤ _ at hw
  rw [he]; omega

#print axioms append
#print axioms power_bound
end
end PowerPack
