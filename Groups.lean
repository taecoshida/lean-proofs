module
public import RealizationV3
@[expose] public section


/-! Arbitrary finite abelian groups and the middle-dimensional regime.
The decomposition follows Blocks/FixedDimension.lean. -/
open Finset
namespace HomotopyTypes.Blocks
noncomputable section

def logSize (G : Type) := Real.log (Nat.card G) / Real.log 2

theorem group_digits (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (r : ℕ) (m : Fin r → ℕ), (∀ i, 2 ≤ m i) ∧
      ((∑ i, Nat.clog 2 (m i) : ℕ) : ℝ) ≤ 4 * logSize G ∧
      Nonempty ((∀ i, ZMod (m i)) ≃+ G) := by
  classical
  obtain ⟨ι, hι, m', hm', ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let m : Fin (Fintype.card ι) → ℕ := fun i => m' (eι i)
  have hm : ∀ i, 2 ≤ m i := fun i => hm' (eι i)
  let e1 : G ≃+ ∀ i, ZMod (m' i) := e.trans (DirectSum.addEquivProd _)
  let e2 : (∀ i, ZMod (m' i)) ≃+ ∀ i, ZMod (m i) :=
    { Equiv.piCongrLeft' (fun i => ZMod (m' i)) eι.symm with
      map_add' := fun f g => by funext i; rfl }
  have hcard : Nat.card G = ∏ i, m i := by
    rw [Nat.card_congr (e1.trans e2).toEquiv, Nat.card_pi]
    simp [Nat.card_zmod]
  set Λ := Real.log (Nat.card G) with hΛ
  have hΛs : Λ = ∑ i, Real.log (m i) := by
    rw [hΛ, hcard, Nat.cast_prod, Real.log_prod]
    intro i _
    have := hm i
    exact_mod_cast (show m i ≠ 0 by omega)
  have hσ : ((∑ i, Nat.clog 2 (m i) : ℕ) : ℝ) ≤ 4 * Λ := by
    rw [hΛs, mul_sum, Nat.cast_sum]
    exact sum_le_sum fun i _ => clog_le_two_mul_log (hm i)
  refine ⟨_,m,hm,hσ.trans ?_,⟨(e1.trans e2).symm⟩⟩
  have hG : 1 ≤ Nat.card G := Nat.card_pos
  have hl : 0 ≤ Λ := Real.log_nonneg (by exact_mod_cast hG)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by change Λ * _ ≤ Λ; nlinarith)

theorem of_digits {n d cap : ℕ}
    (h : ∀ r (m : Fin r → ℕ), (∀ i, 2 ≤ m i) →
      (∑ i, Nat.clog 2 (m i)) ≤ cap → Exchanges (Fin n) d m)
    (G : Type) [AddCommGroup G] [Finite G] (hc : 4 * logSize G ≤ cap) :
    ∃ T : Set (Finset (Fin n)), RealizesTree d T G := by
  obtain ⟨r,m,hm,hb,⟨e⟩⟩ := group_digits G
  obtain ⟨T,_,_,⟨a,b,c,f,g,k,j,⟨u⟩,w⟩,_⟩ := h r m hm (Nat.cast_le.mp (hb.trans hc))
  exact ⟨T,a,b,c,f,g,k,j,⟨u.trans e⟩,w⟩

theorem central_shift {n d a b : ℕ} {x : ℝ} (hx : 0 < x) (hn : 0 < n)
    (hb : b ≤ a) (hd : x*n + a ≤ d) (hc : x*n + a ≤ (n:ℝ) - d) :
    x^a * n.choose d ≤ ((n-a).choose (d-b) : ℝ) := by
  induction a generalizing b with
  | zero =>
    have : b = 0 := by omega
    simp [this]
  | succ a ih =>
    have hx' : 0 < x*n := by positivity
    push_cast at hd hc
    have h : a+1 ≤ d := by exact_mod_cast (show (a:ℝ)+1 ≤ d by linarith)
    have h' : a+1+d ≤ n := by exact_mod_cast (show (a:ℝ)+1+d ≤ n by linarith)
    have hp : (0:ℝ) < n-a := by linarith
    have hx0 : 0 ≤ x * a := by positivity
    rw [pow_succ',mul_assoc]
    cases b with
    | zero =>
      refine (mul_le_mul_of_nonneg_left (ih (b:=0) (by omega) (by linarith) (by linarith)) hx.le).trans ?_
      simp only [Nat.sub_zero]
      have hr := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (n-(a+1)) d)
      rw [show n-(a+1)+1 = n-a by omega,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub (show d ≤ n-a by omega),Nat.cast_sub (show a ≤ n by omega)] at hr
      apply le_of_mul_le_mul_right _ hp
      rw [hr]
      nlinarith only [mul_le_mul_of_nonneg_right (show x*((n:ℝ)-a) ≤ (n:ℝ)-a-d by linarith)
        (Nat.cast_nonneg (α:=ℝ) ((n-a).choose d))]
    | succ b =>
      refine (mul_le_mul_of_nonneg_left (ih (b:=b) (by omega) (by linarith) (by linarith)) hx.le).trans ?_
      have hr := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (n-(a+1)) (d-(b+1)))
      rw [show n-(a+1)+1 = n-a by omega,show d-(b+1)+1 = d-b by omega,
        Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show a ≤ n by omega),Nat.cast_sub (show b ≤ d by omega)] at hr
      apply le_of_mul_le_mul_right _ hp
      rw [mul_comm _ ((n:ℝ)-a), mul_comm _ ((n:ℝ)-a), hr]
      nlinarith only [mul_le_mul_of_nonneg_right (show x*((n:ℝ)-a) ≤ (d:ℝ)-b by
        have hb' : (b:ℝ) ≤ a := by exact_mod_cast (show b ≤ a by omega)
        linarith) (Nat.cast_nonneg (α:=ℝ) ((n-a).choose (d-b)))]

/-- Corollary on the middle range, with an explicit choice of the constant. -/
theorem central_groups (δ : ℝ) (hδ : 0 < δ) (_hδ' : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, δ*n ≤ d → (d:ℝ) ≤ (1-δ)*n →
    ∀ (G : Type) [AddCommGroup G] [Finite G], (Nat.card G : ℝ) ≤ (2:ℝ)^(c*n.choose d) →
      ∃ T : Set (Finset (Fin n)), RealizesTree d T G := by
  refine ⟨(δ/2)^14/4,by positivity,⌈32/δ⌉₊,?_⟩
  intro n hn d hd hd' G _ _ hG
  have h1 : (32:ℝ)/δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (32:ℝ) ≤ n*δ := (div_le_iff₀ hδ).mp h1
  have h3 : 4 ≤ d := by exact_mod_cast (show (4:ℝ) ≤ d by nlinarith)
  have h4 : d+14 ≤ n := by exact_mod_cast (show (d:ℝ)+14 ≤ n by nlinarith)
  apply of_digits (fun _ m hm hc => realization_v3 (by omega) (by omega) m hm hc) G
  have h5 := central_shift (n:=n) (d:=d) (a:=14) (b:=2) (x:=δ/2)
    (by positivity) (by omega) (by omega) (by push_cast; nlinarith) (by push_cast; nlinarith)
  have ha : 2 ≤ (n-15).choose (d-3) := by
    have ht := Nat.choose_le_choose (d-3) (show d-3+1 ≤ n-15 by omega)
    rw [Nat.choose_succ_self_right] at ht
    omega
  have h6 : logSize G ≤ (δ/2)^14/4 * n.choose d := by
    have h7 := Real.log_le_log (by exact_mod_cast (Nat.card_pos (α:=G))) hG
    rw [Real.log_rpow (by norm_num)] at h7
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h7
  refine le_trans (b := ((n-14).choose (d-2) : ℝ)) (by linarith) ?_
  exact_mod_cast (show (n-14).choose (d-2) ≤ (n-14).choose (d-2) + (n-15).choose (d-3) - 2 by omega)
end
end HomotopyTypes.Blocks
#print axioms HomotopyTypes.Blocks.central_groups
