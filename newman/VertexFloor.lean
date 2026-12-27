import SmallDimensions
import Sandwich

/-! Dimension alone excludes the one-simplex case for nontrivial groups. -/
open HomotopyTypes Kalai VertexCost Real Filter Topology
namespace Newman
noncomputable section

theorem floor_bound {d : ℕ} (hd : 2 ≤ d) (G : Type)
    [AddCommGroup G] [Finite G] [Nontrivial G] (q : Bool) : d + 2 ≤ cost q d G := by
  obtain ⟨ha,_,hle,_⟩ := minima G hd
  have h := (vertex_lower_aux G ha).1
  suffices d+2 ≤ ordinary d G by cases q <;> simp [cost,this,this.trans hle]
  by_contra! hn
  have he : ordinary d G = d+1 := by omega
  rw [he] at ha
  obtain ⟨T,_,⟨e⟩⟩ := ha
  have hu := (sandwich_sq (by omega : 1 ≤ d) (n:=d+1) le_rfl).2.1
  rw [Nat.choose_eq_zero_of_lt (by omega : d+1-2 < d),pow_zero] at hu
  have ht := le_maximum T d
  rw [Nat.card_congr e.toEquiv] at ht
  let := Fintype.ofFinite G
  have hv : 1 < Nat.card G := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hm := hv.trans_le ht
  nlinarith

theorem simple_failure {b : ℝ} (h : b < scale)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      x d G ≤ b → ∀ q : Bool, ¬ proposal q d G (e d) := by
  have h0 : target * b < 1 := (inv_mul_lt_iff₀ scale_pos).mpr (by simpa)
  filter_upwards [eventually_ge_atTop 2,((coefficient_limit e he).mul_const b).eventually_lt_const h0,
    he.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with d hd ht he'
  intro G _ _ _ hx q
  have h1 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < target := inv_pos.mpr scale_pos
  have h2 : 0 < 1 + e d := by linarith
  have hu : (1+e d)*target*baseChange d*x d G < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (by positivity) (base_pos d).le)) ht
  have hn : (d:ℝ) < cost q d G := by exact_mod_cast (show d < cost q d G by
    have := floor_bound hd G q; omega)
  rw [proposal_iff G q (by omega),not_le,ratio,lt_div_iff₀
    (mul_pos h1 (zero_lt_one.trans_le (x_ge G d)))]
  linarith only [mul_lt_mul_of_pos_left hu h1,hn]
end
end Newman
#print axioms Newman.floor_bound
#print axioms Newman.simple_failure
