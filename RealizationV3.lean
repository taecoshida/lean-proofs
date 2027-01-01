module
public import Family
public import EndColors
@[expose] public section


/-! Hexagon 2612.07427v3. Full exchange statements at the published capacities.
The construction of a setup from digits is adapted from Blocks/Main.lean. -/
open Finset
namespace HomotopyTypes.Blocks

theorem exchange_track {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]
    {s k N r : ℕ} {A : Type} [LinearOrder A] (F : Frame V s A)
    (L : Track s k N A) (hn : k+3 ≤ Fintype.card V) (m : Fin r → ℕ)
    (hm0 : ∀ i, 2 ≤ m i) (hcap : ∑ i, Nat.clog 2 (m i) ≤ N) :
    Exchanges V (k+2) m := by
  let l := fun i => Nat.clog 2 (m i)
  have hl : ∀ i, 0 < l i := fun i => Nat.clog_pos (by decide) (hm0 i)
  have hm : ∀ i, 1 ≤ m i := fun i => by have := hm0 i; omega
  have hml : ∀ i, m i ≤ 2 ^ l i := fun i => Nat.le_pow_clog (by decide) _
  change ∑ i, l i ≤ N at hcap
  classical
  have hdig := fun i => exists_digits (l i) (m i) (by exact_mod_cast hm i) (by exact_mod_cast hml i)
  choose X x1 x2 x3 using hdig
  let D : Setup V s k N A (Fin r) :=
    { F := F, L := L, ℓ := l, pos := fun i t => offset l i + t, X := X, m := m,
      m_pos := hm, ℓ_pos := hl
      pos_lt := by
        intro i t ht
        have := offset_le l i
        change offset l i + t < _
        omega
      pos_succ := fun i t => rfl
      pos_inj := by
        intro i t i' t' ht ht' h
        have h : offset l i + t = offset l i' + t' := h
        rcases lt_trichotomy i i' with e | rfl | e
        · have := offset_lt l e; omega
        · exact ⟨rfl, by omega⟩
        · have := offset_lt l e; omega
      X_zero := x1, X_last := x2, digit := x3 }
  exact D.family hn

def singleTrack {s k N : ℕ} (L : Layout s k N) : Track s k N (Aux ×ₗ Fin 1) where
  S := L.S
  b := fun _ x => toLex (x,0)
  c := L.col
  col := fun x => (ofLex x).1
  col_b := fun _ _ => rfl
  col_lt := fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inl h)
  card_eq := L.card_eq
  inj u hu v hv _ _ _ h _ _ := L.inj u hu v hv h
  c_ne := L.col_ne
  step := by
    intro u hu
    obtain ⟨M,x,y,hx,hy,e1,e2,h⟩ := L.join u hu
    refine Or.inl ⟨rfl,M,x,y,hx,hy,e1,e2,?_,?_⟩
    · intro he
      have := L.inj _ (by omega) _ hu he
      omega
    · intro z hz v hv he _ _ _ _ hc
      exact h z hz v hv he hc

def room (s d : ℕ) := (s-1).choose (d-2) + (s-2).choose (d-3) - 2

theorem layout_room {s d : ℕ} (hd : 3 ≤ d) (hs : d ≤ s) :
    ∃ M, 0 < M ∧ room s d ≤ M ∧ ∃ L : Layout s (d-2) M, L.col M ≠ L.col 0 := by
  let h := s - (d-2)
  have hh : 2 ≤ h := by unfold h; omega
  have ht : h < s := by unfold h; omega
  have hc := words_length_ge s h (by omega) ht
  have h1 : (s-1).choose (h-1) = (s-1).choose (d-2) := by
    rw [show h-1 = s-1-(d-2) by unfold h; omega]
    exact Nat.choose_symm (by omega)
  have h2 : (s-2).choose (h-1) = (s-2).choose (d-3) := by
    rw [show h-1 = s-2-(d-3) by unfold h; omega]
    exact Nat.choose_symm (by omega)
  rw [h1,h2] at hc
  have h3 : 2 ≤ (s-1).choose (d-2) := by
    have a := Nat.choose_le_choose (d-2) (show d-2+1 ≤ s-1 by omega)
    rw [Nat.choose_succ_self_right] at a
    omega
  have h4 : 1 ≤ (s-2).choose (d-3) := Nat.choose_pos (by omega)
  let M := (words s h).length - 2
  refine ⟨M,by unfold M; omega,by unfold room M; omega,?_⟩
  have hw := full_layout (N := M) hh ht (by unfold M; omega)
  rwa [show s-h = d-2 by unfold h; omega] at hw

/-- Theorem 1.2, including the empty product and every subset of exchanges. -/
theorem realization_v3 {n d r : ℕ} (hd : 3 ≤ d) (hn : d+13 ≤ n)
    (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤ (n-14).choose (d-2) + (n-15).choose (d-3) - 2) :
    Exchanges (Fin n) d m := by
  obtain ⟨s,rfl⟩ : ∃ s, n = s+12*1+1 := ⟨n-13,by omega⟩
  obtain ⟨M,_,hM,L,_⟩ := layout_room (s:=s) hd (by omega)
  change ∑ i, Nat.clog 2 (m i) ≤ room s d at hcap
  have e := exchange_track (finFrame s 1) (singleTrack L) (by rw [Fintype.card_fin]; omega)
    m hm (hcap.trans hM)
  rwa [show d-2+2 = d by omega] at e

/-- Theorem 1.3 with the full factor (p-1)^2, including dimension two. -/
theorem blocks_v3 {s d p r : ℕ} (hp : p.Prime) (h13 : 13 ≤ p)
    (hd : d = 2 ∨ (3 ≤ d ∧ d ≤ s)) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hcap : ∑ i, Nat.clog 2 (m i) ≤
      (p-1)^2 * (if d = 2 then 1 else (s-1).choose (d-2) + (s-2).choose (d-3) - 2)) :
    Exchanges (Fin (s+12*p+1)) d m := by
  have aux : ∀ {k M : ℕ} (L : Layout s k M), 0 < M → L.col M ≠ L.col 0 →
      k ≤ s → (∑ i, Nat.clog 2 (m i)) ≤ (p-1)^2 * M →
      Exchanges (Fin (s+12*p+1)) (k+2) m := by
    intro k M L hM hl hk h
    obtain ⟨B⟩ := exists_track hM L hl hp h13
    rw [mul_comm, pow_two] at h
    exact exchange_track (finFrame s p) B (by rw [Fintype.card_fin]; omega) m hm h
  rcases hd with rfl|⟨hd,hs⟩
  · rw [ite_eq_left rfl] at hcap
    exact aux (emptyLayout s) (by omega) (by simp [emptyLayout]) (by omega) hcap
  rw [ite_eq_right (by omega)] at hcap
  obtain ⟨M,hpos,hM,L,hL⟩ := layout_room hd hs
  have e := aux L hpos hL (by omega) (hcap.trans (Nat.mul_le_mul_left _ hM))
  rwa [show d-2+2 = d by omega] at e

end HomotopyTypes.Blocks
#print HomotopyTypes.Exchanges
#print HomotopyTypes.RealizesTree
#print axioms HomotopyTypes.Blocks.exchange_track
#print axioms HomotopyTypes.Blocks.realization_v3
#print axioms HomotopyTypes.Blocks.blocks_v3
