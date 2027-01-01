module
public import Handoff
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

abbrev X (t : Fin N) := src (D.code t).x
abbrev Y (t : Fin N) := src (D.code t).y
abbrev enter (t : Fin N) := hue (R:=R) (D.gate t).i
abbrev leave (t : Fin N) := hue (R:=R) (D.gate t).j
def work (t : Fin N) : Fin 4 → Finset (Fin n)
  | 0 => D.tri t (D.X t) (D.Y t) (D.enter t)
  | 1 => D.tri t (D.X t) (D.Y t) (wrk 0)
  | 2 => D.tri t (D.X t) (wrk 1) (wrk 0)
  | 3 => D.tri t (wrk 1) (wrk 0) (D.leave t)
def store [DecidableEq R] (t : Fin N) (a : R) :=
  if a = (D.code t).dst then D.tri t (reg a) (wrk 1) (D.leave t)
  else D.tri t (reg a) (D.enter t) (D.leave t)
def initial (t : Fin N) (a : R) := D.tri t (reg a) (D.enter t) (wrk 2)

theorem xy (t : Fin N) : D.X t ≠ D.Y t := fun h => (D.code t).ne (Sum.inl.inj h)
theorem dif (t : Fin N) : D.enter t ≠ D.leave t :=
  fun h => (D.gate t).ne (Sum.inl.inj (Sum.inr.inj h))

theorem work_size (t : Fin N) (u : Fin 4) :
    (D.work t u).card = k+2+1 ∧ ⊥ ∉ D.work t u := by
  fin_cases u <;> simp only [work] <;> apply D.tri_size <;>
    first | exact D.xy t | simp [X,Y,src,wrk,enter,leave,hue]

theorem store_size [DecidableEq R] (t : Fin N) (r : R) :
    (D.store t r).card = k+2+1 ∧ ⊥ ∉ D.store t r := by
  unfold store
  split <;> apply D.tri_size <;> first | exact D.dif t | simp [wrk,reg,src,enter,leave,hue]

theorem init_size (t : Fin N) (r : R) :
    (D.initial t r).card = k+2+1 ∧ ⊥ ∉ D.initial t r := by
  apply D.tri_size <;> simp [wrk,reg,src,enter,hue]

variable [AddCommGroup H] (g : Finset (Fin n) → H)
  (hg : ∀ q, q ∉ Set.range D.row → g q = 0)

def flow (t : Fin N) (u : Part R) := D.read g t ((D.gate t).pair u).1 ((D.gate t).pair u).2

include hg
theorem reset (t : Fin N) (r : R) (h : facetSum g (D.initial t r) = 0) :
    D.incoming g t r = 0 := by
  have a (x) : D.read g t x (wrk 2) = 0 := by
    apply D.dead g hg
    rintro ⟨u,m|m⟩
    · exact ((D.gate t).init_reg u x).1 m
    exact ((D.gate t).init_reg u x).2 m
  have e := D.triangle g hg (x:=reg r) (y:=D.enter t) (z:=wrk 2)
    (by simp [reg,src,enter,hue]) (by simp [reg,src,wrk]) (by simp [enter,hue,wrk]) h
  rw [a,a,add_zero] at e
  exact e

theorem pin (t : Fin N) (x : Pin R) :
    D.read g t (src x) (D.enter t) = pull (D.incoming g t) x := by
  cases x with
  | inl r => rfl
  | inr b => exact D.dead g hg ((D.gate t).ghost b)

theorem sub (t : Fin N) (h : facetSum g (D.work t 0) = 0) :
    D.flow g t (tmp 0) = pull (D.incoming g t) (D.code t).x -
      pull (D.incoming g t) (D.code t).y := by
  rw [← D.pin g hg,← D.pin g hg,eq_sub_iff_add_eq]
  exact D.triangle g hg (x:=D.X t) (y:=D.Y t) (D.xy t) (by simp [X,src,enter,hue])
    (by simp [Y,src,enter,hue]) (show facetSum g (D.tri t (D.X t) (D.Y t) (D.enter t)) = 0 from h)

theorem copy (t : Fin N) (h : ∀ a, a ≠ 0 → facetSum g (D.work t a) = 0) (a : Fin 4) :
    D.flow g t (tmp a) = D.flow g t (tmp 0) := by
  have e₁ := D.triangle g hg (z:=wrk 0) (D.xy t) (by simp [X,src,wrk]) (by simp [Y,src,wrk])
    (h 1 (by decide))
  erw [D.dead g hg ((D.gate t).yz),add_zero] at e₁
  have e₂ := D.triangle g hg (x:=D.X t) (y:=wrk 1) (z:=wrk 0)
    (by simp [X,src,wrk]) (by simp [X,src,wrk]) (by simp [wrk]) (h 2 (by decide))
  rw [D.dead g hg ((D.gate t).xw _),zero_add] at e₂
  have e₃ := D.triangle g hg (x:=wrk 1) (y:=wrk 0) (z:=D.leave t)
    (by simp [wrk]) (by simp [wrk,leave,hue]) (by simp [wrk,leave,hue]) (h 3 (by decide))
  rw [D.dead g hg ((D.gate t).out),add_zero] at e₃
  fin_cases a
  · rfl
  · exact e₁.symm
  · exact e₂.trans e₁.symm
  exact e₃.symm.trans (e₂.trans e₁.symm)

theorem save [DecidableEq R] (t : Fin N)
    (h : ∀ a, a ≠ 0 → facetSum g (D.work t a) = 0)
    (hs : ∀ r, facetSum g (D.store t r) = 0) (r : R) :
    D.outgoing g t r = if r = (D.code t).dst then D.flow g t (tmp 0) else D.incoming g t r := by
  have hr := hs r
  unfold store at hr
  by_cases he : r = (D.code t).dst
  · rw [ite_eq_left he] at hr ⊢
    have a := D.triangle g hg (x:=reg r) (y:=wrk 1) (z:=D.leave t)
      (by simp [reg,src,wrk]) (by simp [reg,src,leave,hue]) (by simp [wrk,leave,hue]) hr
    rw [D.dead g hg ((D.gate t).xw _),zero_add] at a
    exact a.symm.trans (D.copy g hg t h 3)
  rw [ite_eq_right he] at hr ⊢
  have a := D.triangle g hg (x:=reg r) (by simp [reg,src,enter,hue])
    (by simp [reg,src,leave,hue]) (D.dif t) hr
  rw [D.dead g hg ((D.gate t).clear _ _),add_zero] at a
  exact a.symm
end Tape
end Film
end
#print axioms Film.Tape.save
