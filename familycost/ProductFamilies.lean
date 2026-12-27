import VaryingSlots
open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section


variable {I : Type} [Fintype I] [Nontrivial I] (G : I → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] (j : I) {d : ℕ}

def deletions : Prop :=
  ∃ (K : Type) (_ : Fintype K) (m : K → ℕ) (u : I → K → Bool), (∀ k, 2 ≤ m k) ∧
    Nonempty ((∀ k, ZMod (m k)) ≃+ G j) ∧
    (∀ i, Nonempty (groupAt m (u i) ≃+ G i)) ∧ (varying u).card ≤ diameter G

omit [Nontrivial I] in
theorem common_profile (h : diameter G = 0) : deletions G j := by
  have : Nonempty I := ⟨j⟩
  obtain ⟨T,_,_,hc⟩ := common_target G (k:=0) h.le
  obtain ⟨r,m,hm,_,⟨e⟩⟩ := group_digits (G j)
  refine ⟨Fin r,inferInstance,m,fun _ _ => false,hm,⟨e⟩,?_,by simp [varying]⟩
  intro i
  let b : {k : Fin r // false ≠ true} ≃ Fin r :=
    ⟨Subtype.val,fun k => ⟨k,by decide⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨(Layers.pull b (fun k => ZMod (m k))).trans
    ((e.trans (no_slot T G hc j).some).trans (no_slot T G hc i).some.symm)⟩

variable [Nontrivial (G j)]

omit [Nontrivial I] in
theorem realize_deletions (h : deletions G j) (hd : 2 ≤ d) :
    ∃ n, overlap G d (diameter G) n ∧
      (n:ℝ) ≤ alpha d (G j)*d + 420*alpha d (G j)*√d := by
  obtain ⟨K,_,m,u,hm,⟨e⟩,he,hc⟩ := h
  obtain ⟨n,_,hu,hx⟩ := sized hd m hm e
  obtain ⟨Z,B,f,hz,hr,_⟩ := tree_cube hx
  have hh : overlap G d (varying u).card n :=
    ⟨fun i => Z (u i),fun i => change_group (hr (u i)) (he i).some,fun i => lost hz u i⟩
  rw [le_antisymm (minimal_deficit G hh) hc]
  exact ⟨_,hh,hu⟩

theorem bounds (h : deletions G j) (hd : 2 ≤ d) :
    (VertexCost.loss d)⁻¹ ≤ (minimum G d:ℝ)/(alpha d (G j)*d) ∧
    (minimum G d:ℝ)/(alpha d (G j)*d) ≤ gain d ∧
    ((d:ℝ) / (VertexCost.loss d * exp 1)) * x d (G j) ≤ minimum G d ∧
    (minimum G d:ℝ) ≤ 421*d*x d (G j) := by
  obtain ⟨n,hn,hu⟩ := realize_deletions G j h hd
  have hb : (minimum G d:ℝ) ≤ alpha d (G j)*d + 420*alpha d (G j)*√d :=
    (Nat.cast_le.mpr (Nat.sInf_le (s:={n | overlap G d (diameter G) n}) hn)).trans hu
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha := alpha_ge (G j) d
  refine ⟨lower G j hd,?_,fixed_lower G j hd,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    refine hb.trans (le_of_eq ?_)
    unfold gain
    have hs : 0 < √(d:ℝ) := by positivity
    field_simp
    linarith only [sq_sqrt hp.le]
  have hx := (phi_bounds ha).1
  rw [alpha_spec] at hx
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : √(d:ℝ) ≤ (d:ℝ) := by nlinarith [sq_sqrt hp.le]
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right hx hp.le]

theorem uniform_deletions (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (J : Type) [Fintype J] [Nontrivial J]
      (H : J → Type) [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)]
      (t : J) [Nontrivial (H t)], deletions H t →
      |(minimum H d:ℝ)/(alpha d (H t)*d)-1| < ε := by
  filter_upwards [eventually_ge_atTop 2,
      loss_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)),
      gain_limit.eventually (gt_mem_nhds (show 1 < 1+ε by linarith))]
    with d hd hl hu
  intro J _ _ H _ _ t _ hh
  obtain ⟨ha,hb,_⟩ := bounds H t hh hd
  change 1-ε < (VertexCost.loss d)⁻¹ at hl
  change gain d < 1+ε at hu
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms common_profile
#print axioms realize_deletions
#print axioms bounds
#print axioms uniform_deletions
end
end SingleSlot.Quantitative
