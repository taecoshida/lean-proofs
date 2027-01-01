module
public import ReverseProgram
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

theorem realize {d N : ℕ} (hd : 2 ≤ d) (hn : d+4 ≤ n)
    (hs : Space n (min d (n-d-2)) (Registers.w (Fintype.card I)) N)
    (hc : cost b a ≤ N) :
    ∃ M : Board n d (Key (Reg I) N), Nonempty (Plays M (matrix b a)) := by
  have hw : Fintype.card (Reg I) + 13 ≤ Registers.w (Fintype.card I) := by
    simp [Reg,Registers.w]
  rcases le_total d (n-d-2) with h|h
  · rw [min_eq_left h] at hs
    obtain ⟨o,⟨A⟩⟩ := direct b a hc
    exact fits hd hw hs o A
  rw [min_eq_right h] at hs
  obtain ⟨o,⟨A⟩⟩ := backward b a hc
  obtain ⟨M,⟨p⟩⟩ := fits (by omega : 2 ≤ n-d-2) hw hs o A
  let _ : NeZero n := ⟨by omega⟩
  have ee : n = (n-d-2)+d+2 := by omega
  exact ⟨M.dual ee,⟨p.dual ee⟩⟩

end Script
end Film
end
#print axioms Film.Script.realize
