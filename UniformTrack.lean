module
public import TrackInputs
public import SpaceEstimates
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section

variable {n w q d : ℕ}
/-- One root, s main vertices, and w disjoint auxiliary columns of size p. -/
def Space (n q w N : ℕ) :=
  ∃ (s p : ℕ) (e : Color ↪ Fin w), q ≤ s ∧ 1 ≤ p ∧ n = 1+s+w*p ∧
    Nonempty (Wide s (q-2) N w p e)

theorem uniform (hw : 8 ≤ w) (hn : 32*w^2+4 ≤ n) (hq : 2 ≤ q) (hh : 2*q ≤ n-2) :
    ∃ N, 0 < N ∧ Space n q w N ∧ (n-2).choose q ≤ denom w * N := by
  let e := colors hw
  rcases le_total (16*w^2*q) n with hl|hl
  · obtain ⟨p,hp,hwp,hu,hl'⟩ := prime hw hq hl
    have hwp' : 16*(w*p) ≤ n := by linarith only [hu,Nat.mul_le_mul_left (8*w*p) hq]
    let s := n-1-w*p
    have hs : q ≤ s := by unfold s; omega
    obtain ⟨M,hpos,hM,L,hL⟩ := base hq hs
    have he : s-1 = n-2-w*p := by unfold s; omega
    rw [he] at hM
    have ht := Registers.exists_track e hpos L hL hp hwp (by omega)
    have hh' : 0 < p-1 := by omega
    exact ⟨_,Nat.mul_pos hpos (Nat.mul_pos hh' hh'),
      ⟨s,p,e,hs,by omega,by unfold s;omega,ht⟩,sparse hw hq hh hu hl' hM⟩
  have h0 : w ≤ w^2 := by nlinarith
  let s := n-1-w
  have hs : q ≤ s := by unfold s; omega
  obtain ⟨M,hpos,hM,L,_⟩ := base hq hs
  have he : s-1 = n-2-w := by unfold s; omega
  rw [he] at hM
  exact ⟨M,hpos,⟨s,1,e,hs,le_rfl,by unfold s;omega,⟨oneBlock e L⟩⟩,dense hw hq hh hn hl hM⟩

theorem capacity (hw : 8 ≤ w) (hn : 32*w^2+4 ≤ n) (hd : 2 ≤ d) (hnd : d+4 ≤ n) :
    ∃ N, 0 < N ∧ Space n (min d (n-d-2)) w N ∧
      ((n-2).choose d:ℝ) / (10000 * (w:ℝ)^4 * 4^w) ≤ N := by
  let q := min d (n-d-2)
  obtain ⟨N,hN,hS,hc⟩ := uniform hw hn (q:=q) (by unfold q;omega) (by unfold q;omega)
  have he : (n-2).choose q = (n-2).choose d := by
    unfold q
    rcases le_total d (n-d-2) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,show n-d-2=n-2-d by omega,Nat.choose_symm (by omega)]
  rw [he,denom,mul_comm _ N] at hc
  refine ⟨N,hN,hS,(div_le_iff₀ (by positivity)).mpr ?_⟩
  exact_mod_cast hc

#print axioms uniform
#print axioms capacity
end
end Registers
