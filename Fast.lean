module
public import LargeGroups
public import Slow
@[expose] public section


/-! Arbitrarily large groups with a uniformly smaller realization cost. -/
open Real Filter Topology HomotopyTypes HomotopyTypes.Blocks VertexCost
namespace Kalai
noncomputable section

theorem high_order {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (hlt : a < L d) (N : ℕ) :
    ∃ (n : ℕ) (T : Set (Finset (Fin n))), treeAt d (Homology T d) n ∧
      N+1 < Nat.card (Homology T d) ∧ a * (n:ℝ)^d ≤ d.factorial * logSize (Homology T d) := by
  have ht : Tendsto (fun n : ℕ => a * (n:ℝ)^d) atTop atTop :=
    ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  obtain ⟨n,⟨T,h,hp,hh⟩,hn⟩ := ((dense_trees hd ha hlt).and
    (ht.eventually (eventually_gt_atTop ((d.factorial:ℝ)*(log ((N+1:ℕ):ℝ)/log 2))))).exists
  refine ⟨n,T,h,?_,hh⟩
  by_contra! he
  have hlog := log_le_log (by positivity : (0:ℝ) < Nat.card (Homology T d))
    (Nat.cast_le.mpr he : (Nat.card (Homology T d):ℝ) ≤ ((N+1:ℕ):ℝ))
  exact hn.not_ge (hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog (log_pos (by norm_num)).le) (Nat.cast_nonneg _)))

def fast (d : ℕ) (a : ℝ) := ((d.factorial:ℝ)/a)^((d:ℝ)⁻¹)

theorem normalized_upper {d n : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (h : treeAt d G n)
    (hb : a * (n:ℝ)^d ≤ d.factorial * logSize G) (q : Bool) :
    (cost q d G:ℝ) / x d G ≤ fast d a := by
  have hx : 0 < logSize G := lt_of_lt_of_le zero_lt_one (size_ge G)
  have hn : cost q d G ≤ n := by
    cases q
    · exact Nat.sInf_le (s:={k | admits d G k}) (tree_admits G h)
    · exact Nat.sInf_le (s:={k | treeAt d G k}) h
  rw [x,div_le_iff₀ (by positivity),fast,← mul_rpow (by positivity) hx.le]
  refine le_trans (Nat.cast_le.mpr hn) ?_
  have h1 : (n:ℝ)^d ≤ (d.factorial:ℝ) / a * logSize G := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]; exact hb
  exact (pow_rpow_inv_natCast (Nat.cast_nonneg (α:=ℝ) n) (by omega : d ≠ 0)).symm.le.trans
    (rpow_le_rpow (by positivity) h1 (by positivity))

theorem strict_gap {d : ℕ} (hd : 6 ≤ d) :
    ∃ a, 0 < a ∧ a < L d ∧ fast d a < base d := by
  have h : density d < L d := RankGap.separation d hd
  obtain ⟨a,ha,hh⟩ := exists_between h
  have hp := density_pos d
  have hp' : 0 < a := hp.trans ha
  have hd' : 0 < d := by omega
  refine ⟨a,hp',hh,?_⟩
  unfold fast base
  exact rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left (by positivity) hp ha) (by positivity)
end
end Kalai
#print axioms Kalai.high_order
#print axioms Kalai.strict_gap
