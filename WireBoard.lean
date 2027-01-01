module
public import Replay
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

variable [Fintype R] [DecidableEq R] {U W : Type} {C : Matrix W U ℤ}

theorem realize (A : History D.code C) : ∃ M : Board n (k+2) (Key R N), Nonempty (Plays M C) := by
  obtain ⟨M,hr,hc⟩ := D.board
  let v (u : U) (q) := M.B q (A.source u,tmp 0)
  let g (u : U) := Film.extend D.row (v u)
  have z (u) := zero_ext D.row (v u)
  have H (u : U) (j : Key R N) : facetSum (g u) (D.face j) =
      if j = (A.source u,tmp 0) then 1 else 0 := by
    rw [← hc]
    have hg : ∀ q, q ∉ Set.range M.r → g u q = 0 := by rw [hr]; exact z u
    rw [M.reduce _ hg]
    have e : g u ∘ M.r = v u := by
      rw [hr]
      exact funext (val_ext D.uniq (v u))
    rw [e]
    have eq : act M.M (v u) j = (M.M * M.B) j (A.source u,tmp 0) := by
      simp only [act,smul_eq_mul,Matrix.mul_apply,v]
    rw [eq,M.right,Matrix.one_apply]
  refine ⟨M,⟨{
    input := ⟨fun u => (A.source u,tmp 0),fun _ _ h => A.source.injective (congrArg Prod.fst h)⟩
    output := ⟨fun i => (A.pick i,pre (A.tap i)),fun _ _ h => A.pick.injective (congrArg Prod.fst h)⟩
    a := fun u => D.amp A u (g u)
    b := fun i => D.orient (A.pick i) (A.tap i) * D.eps (A.pick i)
    aa := fun u => D.unit_amp A u _ (z u) (H u)
    bb := fun i => by rw [mul_mul_mul_comm,D.orient_sq,D.eps_sq,one_mul]
    coeff := ?_
  }⟩⟩
  intro i u
  have hv : g u (D.row (A.pick i,pre (A.tap i))) = v u (A.pick i,pre (A.tap i)) :=
    val_ext D.uniq _ _
  change v u (A.pick i,pre (A.tap i)) = _
  rw [← hv,D.orient_eq (g u),(D.stream A u _ (z u) (H u) _).1,A.result]
  ring

end Tape
end Film
end
#print axioms Film.Tape.realize
