module
public import Sweep
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
namespace Script
variable {R U W I J : Type} {m n k l : ℕ}
open SingleSlot
abbrev Addr (k l : ℕ) := Fin k × K l
abbrev pin (I : Type) (j : Fin k) (t : Fin l) : Labels k l I := .inl (j,t)
abbrev out (l : ℕ) (j : Fin k) (i : I) : Labels k l I := .inr (j,i)

def marked (I : Type) (j : Fin k) (t : K l) : Set (Labels k l I) :=
  {w | ∃ r : Fin l, w = pin I j r ∧ r.succ = t}

@[simp] theorem mark_zero (j : Fin k) : marked I j (0 : K l) = ∅ := by
  ext w; simp [marked]

@[simp] theorem mark_next (j : Fin k) (r : Fin l) : marked I j r.succ = {pin I j r} := by
  ext w; simp [marked]

def permanent (I : Type) (j : Fin k) (l : ℕ) := Set.range (pin (l:=l) I j)
def labels (I : Type) (j : Fin k) (l : ℕ) := permanent I j l ∪ Set.range (out (I:=I) l j)
def addrs (j : Fin k) (l : ℕ) := Set.range (fun t : K l => (j,t))

theorem marked_all (j : Fin k) :
    (⋃ t ∈ (univ : Finset (K l)), marked I j t) = permanent I j l := by
  ext w
  simp [marked,permanent,Set.mem_range,eq_comm]

theorem addr_all (j : Fin k) :
    (⋃ t ∈ (univ : Finset (K l)), ({(j,t)} : Set (Addr k l))) = addrs j l := by
  ext w; simp [addrs,Set.mem_range,eq_comm]

theorem addr_union :
    (⋃ j ∈ (univ : Finset (Fin k)), addrs j l) = Set.univ := by
  ext ⟨j,t⟩;simp [addrs,Set.mem_range]

theorem label_union :
    (⋃ j ∈ (univ : Finset (Fin k)), labels I j l) = Set.univ := by
  ext w
  rcases w with ⟨j,r⟩|⟨j,i⟩ <;> simp [labels,permanent,pin,out,Set.mem_range]

theorem label_dis (i j : Fin k) (hne : i ≠ j) : Disjoint (labels I i l) (labels I j l) := by
  rw [Set.disjoint_left]
  rintro _ (⟨r,rfl⟩|⟨r,rfl⟩) (⟨s,he⟩|⟨s,he⟩) <;> simp [pin,out,hne.symm] at he

variable (b : Fin k → Fin l → ℕ) (a : Fin k → K l → I → ℕ)

def matrix : Matrix (Labels k l I) (Addr k l) ℤ :=
  .of fun w => match w with
   | .inl (j,r) => b j r • basis (j,r.succ)
   | .inr (j,i) => ∑ t, a j t i • basis (j,t)

def costB (j : Fin k) (t : K l) : ℕ :=
  Fin.cases 0 (fun r => 6 * Nat.log 2 (b j r)) t

theorem coeff (j : Fin k) (i : I) (p : Addr k l) :
    matrix b a (out l j i) p = if p.1 = j then (a j p.2 i : ℤ) else 0 := by
  obtain ⟨u,t⟩ := p
  change (∑ v, a j v i • basis (j,v)) (u,t) = _
  by_cases h : u = j <;> simp [Finset.sum_apply,basis,h]

def permanentValue (I : Type) (j : Fin k) (t : K l) : Labels k l I → ℤ :=
  Fin.cases 0 (fun r => b j r • basis (pin I j r)) t

variable [Fintype I]
def costRow (j : Fin k) (t : K l) := 4 + costB b j t + price (a j t)
def costSlot (j : Fin k) := (∑ t, costRow b a j t) + 2 * Fintype.card I
def cost := ∑ j, costSlot b a j

theorem opposite (j : Fin k) (t : K l) :
    permanentValue b I j t + (∑ i, a j t i • basis (out l j i)) = (matrix b a)ᵀ (j,t) := by
  funext w
  rcases w with ⟨u,r⟩|⟨u,i⟩
  · have he : matrix b a (.inl (u,r)) (j,t) = (b u r • basis (u,r.succ)) (j,t) := rfl
    rw [Matrix.transpose_apply,he]
    cases t using Fin.cases with
    | zero => simp [permanentValue,basis,out,eq_comm]
    | succ v =>
      by_cases e : j = u <;> by_cases e' : r = v <;>
        simp [permanentValue,basis,out,pin,e,e',Ne.symm,eq_comm]
  · change _ = matrix b a (out l u i) (j,t)
    rw [coeff]
    have he : permanentValue b I j t (out l u i) = 0 := by
      cases t using Fin.cases <;> simp [permanentValue,pin,out,basis]
    change (permanentValue b I j t + _) (out l u i) = _
    rw [Pi.add_apply,he,zero_add]
    by_cases e : j = u <;> simp [basis,out,e,Ne.symm,eq_comm]

end Script
end Film
end
#print axioms Film.Script.opposite
