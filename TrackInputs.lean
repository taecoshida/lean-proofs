module
public import FlexibleTrack
public import Avoidance
@[expose] public section

open Finset HomotopyTypes HomotopyTypes.Blocks
namespace Registers
noncomputable section

variable {n w p s q M : ℕ}
def colors (hw : 8 ≤ w) : Color ↪ Fin w :=
  (Fintype.equivFin Color).toEmbedding.trans (Fin.castLEEmb
    ((show Fintype.card Color = 8 by decide).trans_le hw))

def oneBlock (e : Color ↪ Fin w) (L : Layout s q M) : Wide s q M w 1 e where
  S := L.S
  b := fun _ x => toLex (x,0)
  c := L.col
  col_b := fun _ _ => rfl
  card_eq := L.card_eq
  inj u hu v hv _ _ _ h _ _ := L.inj u hu v hv h
  c_ne := L.col_ne
  step := by
    intro u hu
    obtain ⟨V,x,y,hx,hy,e₁,e₂,h⟩ := L.join u hu
    refine Or.inl ⟨rfl,V,x,y,hx,hy,e₁,e₂,?_,?_⟩
    · intro he
      have := L.inj _ (by omega) _ hu he; omega
    · intro z hz v hv he _ _ _ _ _ hc
      exact h z hz v hv he hc

theorem base (hq : 2 ≤ q) (hs : q ≤ s) :
    ∃ M : ℕ, 0 < M ∧ (s-1).choose (q-2) ≤ 3*M ∧
      ∃ L : Layout s (q-2) M, L.col M ≠ L.col 0 := by
  rcases hq.eq_or_lt with h|h
  · subst q
    exact ⟨1,by decide,by simp,emptyLayout s,by simp [emptyLayout]⟩
  obtain ⟨M,hp,hr,hL⟩ := layout_room h hs
  refine ⟨M,hp,?_,hL⟩
  unfold room at hr
  omega

theorem prime (hw : 8 ≤ w) (hq : 2 ≤ q) (hc : 16*w^2*q ≤ n) :
    ∃ p : ℕ, p.Prime ∧ w ≤ p ∧ 8*w*p*q ≤ n ∧ n ≤ 32*w*q*(p-1) := by
  let a := n / (16*w*q)
  have hh : 0 < 16*w*q := by positivity
  have hwa : w ≤ a := (Nat.le_div_iff_mul_le hh).mpr (by linarith only [hc])
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hle : n < p * (16*w*q) := (Nat.div_lt_iff_lt_mul hh).mp h₁
  have hk : a*(16*w*q) ≤ n := Nat.div_mul_le_self _ _
  refine ⟨p,hp,by omega,?_,?_⟩
  · linarith only [Nat.mul_le_mul_right (8*w*q) h₂,hk]
  linarith only [hle,Nat.mul_le_mul_left (16*w*q) (by omega : p ≤ 2*(p-1))]

#print axioms prime
end
end Registers
