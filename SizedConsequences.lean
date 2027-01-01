module
public import SizedFamily
@[expose] public section

open HomotopyTypes HomotopyTypes.Blocks Layers VertexCost Real Filter Topology
namespace SingleSlot.Quantitative
noncomputable section
variable {I : Type} [Fintype I] [Nontrivial I] {n d k : ℕ}
variable (T : Type) [AddCommGroup T] [Finite T] (G : I → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]

theorem sized_criterion (hd : 2 ≤ d) (hn : d + outlay G k ≤ n) :
    prescribed T G d k n ↔ compatible T G k := by
  refine ⟨fun h => (criterion T G hd k).mp ⟨_,h⟩,fun h => ?_⟩
  obtain ⟨Y,e,hj⟩ := sized_joint T G hd hn h
  refine ⟨diagonalTree Y e,hj.targets,?_,?_⟩
  · intro i
    rw [hj.intersection]
    exact hj.deficit _
  rw [hj.intersection]
  exact hj.commonH

theorem sized_deficit (hd : 2 ≤ d) (hn : d + outlay G (diameter G) ≤ n) :
    IsLeast {k | overlap G d k n} (diameter G) := by
  obtain ⟨T,_,_,ht⟩ := common_target G (k:=diameter G) le_rfl
  obtain ⟨Z,hz,he,_⟩ := (sized_criterion T G hd hn).mpr ht
  exact ⟨⟨Z,hz,he⟩,fun _ h => minimal_deficit G h⟩


theorem within (hd : 2 ≤ d) :
    minimum G d ≤ d + outlay G (diameter G) :=
  Nat.sInf_le (s:={n | overlap G d (diameter G) n}) (sized_deficit G hd le_rfl).1

def factorBudget (I : Type) [Fintype I] :=
  100 * ((Fintype.card I:ℝ)+1) * ((Fintype.card I:ℝ)+2)

theorem explicit_upper (j : I) [Nontrivial (G j)] (hd : 2 ≤ d)
    (hj : ∀ i, logSize (G i) ≤ logSize (G j)) :
    (minimum G d:ℝ) ≤ d + factorBudget I * logSize (G j) := by
  refine (Nat.cast_le (α:=ℝ) |>.mpr (within G hd)).trans ?_
  rw [Nat.cast_add,factorBudget,mul_assoc]
  exact add_le_add_right ((outlay_le G _).trans
    (mul_le_mul_of_nonneg_left (max_budget G j hj) (by positivity))) _

theorem sublinear (L : ℕ → ℝ) (hL : Tendsto (fun d : ℕ => L d / d) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : I → Type) [∀ i, AddCommGroup (H i)]
      [∀ i, Finite (H i)] (t : I) [Nontrivial (H t)],
      (∀ i, logSize (H i) ≤ logSize (H t)) → logSize (H t) ≤ L d →
      |(minimum H d:ℝ)/(alpha d (H t)*d)-1| < ε := by
  have hlim : Tendsto (fun d : ℕ => factorBudget I * (L d/d)) atTop (𝓝 0) :=
    by simpa using hL.const_mul (factorBudget I)
  filter_upwards [eventually_ge_atTop 2,
      loss_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)),
      hlim.eventually (gt_mem_nhds hε)] with d hd hl hu
  intro H _ _ t _ hj hx
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₁ := lower H t hd
  have ha := alpha_ge (H t) d
  have h₂ : (minimum H d:ℝ)/(alpha d (H t)*d) < 1+ε := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp
      (le_mul_of_one_le_left hp.le ha))
    apply (div_lt_iff₀ hp).mpr
    change factorBudget I * (L d / d) < ε at hu
    rw [← mul_div_assoc,div_lt_iff₀ hp] at hu
    refine (explicit_upper H t hd hj).trans_lt ?_
    have hq := mul_le_mul_of_nonneg_left hx (by unfold factorBudget; positivity : 0 ≤ factorBudget I)
    linarith only [hq,hu]
  change 1-ε < (VertexCost.loss d)⁻¹ at hl
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable (A H : Type) [AddCommGroup A] [AddCommGroup H] [Finite A] [Finite H]

theorem sized_pair (hd : 2 ≤ d)
    (hn : d + 300 * (1 + dist A H + (Nat.log 2 (Nat.card A) + Nat.log 2 (Nat.card H))) ≤ n) :
    solved (Fin n) d A H ∧ cubeAt A H d n := by
  let G : Bool → Type := Bool.rec A H
  let ag : ∀ i, AddCommGroup (G i) := Bool.rec (motive:=fun i => AddCommGroup (G i))
    (inferInstanceAs (AddCommGroup A)) (inferInstanceAs (AddCommGroup H))
  let fg : ∀ i, Finite (G i) := Bool.rec (motive:=fun i => Finite (G i))
    (inferInstanceAs (Finite A)) (inferInstanceAs (Finite H))
  have hh : ∀ (i j : Bool) (p : Nat.Primes) t, @profile (G i) (ag i) p t ≤ @profile (G j) (ag j) p t + dist A H := by
    intro i j p t
    cases i <;> cases j
    · exact Nat.le_add_right _ _
    · exact (gap_at (A:=A) (H:=H) p t).1
    · exact (gap_at (A:=A) (H:=H) p t).2
    · exact Nat.le_add_right _ _
  obtain ⟨T,_,_,ht⟩ := @meet_group Bool (dist A H) _ _ G ag fg hh
  have hb : d + outlay G (dist A H) ≤ n := by
    rw [outlay,pool,Fintype.sum_bool,Fintype.card_bool,add_comm (Nat.log _ _)]
    exact hn
  obtain ⟨Y,e,⟨j,_,tr⟩⟩ := @sized_joint Bool _ _ d n (dist A H) T _ _ G ag fg hd hb ht
  have hc := cube j
  exact ⟨path j (tr false) (tr true),
    filled Y e,tops d Y,fun i b => e (i,b),hc,j.trees,tr false,tr true,
    fun u v => ⟨cube_extra hc u v,cube_distance hc u v⟩⟩

end
end SingleSlot.Quantitative
#print axioms SingleSlot.Quantitative.sized_criterion
#print axioms SingleSlot.Quantitative.sized_deficit
#print axioms SingleSlot.Quantitative.sized_pair
#print axioms SingleSlot.Quantitative.explicit_upper
#print axioms SingleSlot.Quantitative.sublinear
