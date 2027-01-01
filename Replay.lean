module
public import SourceSignal
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

variable {U W : Type} [DecidableEq R]
def Op.change (o : Op R) (x : R → ℤ) (b : ℤ) (r : R) :=
  if r = o.dst then pull x o.x - pull x o.y + b else x r

structure History (code : Fin N → Op R) (C : Matrix W U ℤ) where
  source : U ↪ Fin N
  pick : W ↪ Fin N
  tap : W → R
  value : ℕ → R → U → ℤ
  init : ∀ r u, value 0 r u = 0
  birth : ∀ u, (code (source u)).x = .inr false ∧ (code (source u)).y = .inr true
  next : ∀ (t : Fin N) r u, value (t.val+1) r u =
    (code t).change (fun a => value t a u) (if t = source u then 1 else 0) r
  result : ∀ i u, value (pick i) (tap i) u = C i u

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

variable {C : Matrix W U ℤ} (A : History D.code C)
variable (u : U) (g : Finset (Fin n) → ℤ)
  (hg : ∀ q, q ∉ Set.range D.row → g q = 0)
  (he : ∀ j, facetSum g (D.face j) = if j = (A.source u,tmp 0) then 1 else 0)

def amp := D.eps (A.source u) * D.flow g (A.source u) (tmp 0)
include hg he
theorem unit_amp : D.amp A u g * D.amp A u g = 1 := by
  have h := he (A.source u,tmp 0)
  rw [ite_eq_left rfl] at h
  rw [amp,mul_mul_mul_comm,D.eps_sq,D.first_sign g _ hg (A.birth u).1 (A.birth u).2 h,one_mul]

omit hg in
theorem usual (t : Fin N) : D.regular g t := by
  intro a ha
  rw [he,ite_eq_right (fun e => ha (congrArg Prod.snd e))]

theorem stream (t : Fin N) :
    (∀ r, D.incoming g t r = D.eps t * D.amp A u g * A.value t r u) ∧
    (∀ r, D.outgoing g t r = D.eps t * D.amp A u g * A.value (t.val+1) r u) := by
  induction t using WellFounded.induction (measure (fun a : Fin N => a.val)).wf with
  | h t ih =>
    have hr := D.usual A u g he t
    have hi (r) : D.incoming g t r = D.eps t * D.amp A u g * A.value t r u := by
      rw [D.load g hg t hr]
      split
      · next h => rw [h,A.init,mul_zero]
      next h =>
        rw [(ih (previous t h) (by change (previous t h).val < t.val; simp [previous];omega)).2,
          show (previous t h).val+1 = t.val by simp [previous];omega,
          D.eps_step t h,smul_eq_mul]
        ring
    refine ⟨hi,fun r => ?_⟩
    rw [D.write g hg t hr,A.next,Op.change]
    by_cases h : r = (D.code t).dst
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases ht : t = A.source u
      · subst t
        rw [(A.birth u).1,(A.birth u).2,ite_eq_left rfl]
        simp only [pull,sub_self,zero_add,mul_one,amp,← mul_assoc,D.eps_sq,one_mul]
      have hh : facetSum g (D.work t 0) = 0 :=
        (he (t,tmp 0)).trans (ite_eq_right (fun h => ht (congrArg Prod.fst h)))
      rw [D.sub g hg t hh,ite_eq_right ht,add_zero,mul_sub]
      have hh' (x : Pin R) : pull (D.incoming g t) x =
          D.eps t * D.amp A u g * pull (fun a => A.value t a u) x := by
        cases x
        · exact hi _
        simp [pull]
      rw [hh',hh']
    rw [ite_eq_right h,ite_eq_right h,hi]

end Tape
end Film
end
#print axioms Film.Tape.stream
