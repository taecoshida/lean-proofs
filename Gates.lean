module
public import IntegralTest
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

abbrev Pin (R : Type) := R ⊕ Bool
abbrev Col (R : Type) := Pin R ⊕ Color ⊕ Fin 3
abbrev Part (R : Type) := R ⊕ R ⊕ Fin 4
abbrev src (x : Pin R) : Col R := .inl x
abbrev reg (r : R) : Col R := src (.inl r)
abbrev hue (c : Color) : Col R := .inr (.inl c)
abbrev wrk (j : Fin 3) : Col R := .inr (.inr j)
abbrev pre (r : R) : Part R := .inl r
abbrev post (r : R) : Part R := .inr (.inl r)
abbrev tmp (i : Fin 4) : Part R := .inr (.inr i)

structure Op (R : Type) where
  dst : R
  x : Pin R
  y : Pin R
  ne : x ≠ y

def pull [Zero H] (a : R → H) : Pin R → H
  | .inl r => a r
  | .inr _ => 0

def Op.apply [DecidableEq R] [AddCommGroup H] (o : Op R) (a : R → H) (r : R) :=
  if r = o.dst then pull a o.x - pull a o.y else a r

structure Gate (R : Type) where
  op : Op R
  i : Color
  j : Color
  ne : i ≠ j

namespace Gate
variable (G : Gate R)

def pair : Part R → Col R × Col R
  | .inl r => (reg r,hue G.i)
  | .inr (.inl r) => (reg r,hue G.j)
  | .inr (.inr 0) => (src G.op.x,src G.op.y)
  | .inr (.inr 1) => (src G.op.x,wrk 0)
  | .inr (.inr 2) => (wrk 1,wrk 0)
  | .inr (.inr 3) => (wrk 1,hue G.j)

theorem valid (u : Part R) : (G.pair u).1 ≠ (G.pair u).2 := by
  rcases u with r|r|a
  · simp [pair,reg,src,hue]
  · simp [pair,reg,src,hue]
  fin_cases a <;> simp [pair,src,hue,wrk,G.op.ne]

set_option maxHeartbeats 500000 in
theorem distinct (a b : Part R) (h : G.pair a = G.pair b) : a = b := by
  rcases a with r|r|u <;> rcases b with t|t|v
  all_goals try fin_cases u
  all_goals try fin_cases v
  all_goals simp [pair,reg,src,hue,wrk,G.ne,G.ne.symm] at h ⊢
  all_goals exact h

theorem oriented (a b : Part R) : G.pair a ≠ (G.pair b).swap := by
  rcases a with r|r|u <;> rcases b with t|t|v
  all_goals try fin_cases u
  all_goals try fin_cases v
  all_goals simp [pair,reg,src,hue,wrk,G.op.ne]

def live (a b : Col R) :=
  ∃ u, G.pair u = (a,b) ∨ G.pair u = (b,a)

theorem incident {a : Col R} {c : Color} (h : G.live a (hue c)) : G.i = c ∨ G.j = c := by
  obtain ⟨(r|r|u),h⟩ := h
  · simp [pair,reg,src,hue] at h; exact Or.inl h.2
  · simp [pair,reg,src,hue] at h; exact Or.inr h.2
  fin_cases u <;> simp [pair,src,hue,wrk] at h
  exact Or.inr h.2

theorem ghost (b : Bool) : ¬G.live (src (.inr b)) (hue G.i) := by
  rintro ⟨(r|r|u),h⟩
  · simp [pair,reg,src,hue] at h
  · simp [pair,reg,src,hue] at h
  fin_cases u <;> simp [pair,src,hue,wrk] at h

theorem init_reg (u : Part R) (a : Col R) : G.pair u ≠ (a,wrk 2) ∧ G.pair u ≠ (wrk 2,a) := by
  rcases u with r|r|i
  · simp [pair,reg,src,hue,wrk]
  · simp [pair,reg,src,hue,wrk]
  fin_cases i <;> simp [pair,src,hue,wrk]

theorem clear (a b : Color) : ¬G.live (hue a) (hue b) := by
  rintro ⟨(r|r|u),h⟩
  · simp [pair,reg,src,hue] at h
  · simp [pair,reg,src,hue] at h
  fin_cases u <;> simp [pair,src,hue,wrk] at h

theorem yz : ¬G.live (src G.op.y) (wrk 0) := by
  rintro ⟨(r|r|u),h⟩
  · simp [pair,reg,src,hue,wrk] at h
  · simp [pair,reg,src,hue,wrk] at h
  fin_cases u <;> simp [pair,src,hue,wrk,G.op.ne] at h

theorem xw (a : Pin R) : ¬G.live (src a) (wrk 1) := by
  rintro ⟨(r|r|u),h⟩
  · simp [pair,reg,src,hue,wrk] at h
  · simp [pair,reg,src,hue,wrk] at h
  fin_cases u <;> simp [pair,src,hue,wrk] at h

theorem out : ¬G.live (wrk 0) (hue G.j) := by
  rintro ⟨(r|r|u),h⟩
  · simp [pair,reg,src,hue,wrk] at h
  · simp [pair,reg,src,hue,wrk] at h
  fin_cases u <;> simp [pair,src,hue,wrk] at h
end Gate
end Film
end
#print axioms Film.Gate.distinct
#print axioms Film.Gate.incident
