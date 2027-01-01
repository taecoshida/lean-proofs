module
public import Std
@[expose] public section

namespace Interference
-- t counts previous bits. d is absolute difference, p its prefix mass,
-- y the magnitude of the slow channel, u the prefix mass of changed digits.
structure Bounds (d p y u : Nat → Nat) (b c : Nat → Bool) (N : Nat) : Prop where
  init : d 0 = 0 ∧ p 0 = 0 ∧ u 0 = 0 ∧ y 0 = 1
  slow : ∀ t, t < N → 4*y t ≤ y (t+1) ∧ y (t+1) ≤ 11*y t
  ps : ∀ t, t < N → p (t+1) = p t + d t
  us : ∀ t, t < N → u (t+1) = u t + (if b t = c t then 0 else y t)
  leading : ∀ t, t < N → 32*d t ≤ d (t+1) + 32*p t + u (t+1)
  start : ∀ t, t < N → d t = 0 → p t = 0 → u t = 0 →
    d (t+1) = if b t = c t then 0 else y t

theorem separate {d p y u b c N} (H : Bounds d p y u b c N)
    (he : d N = 0) : ∀ j, j < N → b j = c j := by
  suffices ∀ t, t ≤ N → 0 < y t ∧
      ((d t = 0 ∧ p t = 0 ∧ u t = 0 ∧ ∀ j, j < t → b j = c j) ∨
      (0 < d t ∧ 15*p t ≤ d t ∧ u t ≤ d t ∧ y t ≤ 11*d t)) by
    rcases (this N (by omega)).2 with h|h
    · exact h.2.2.2
    · omega
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨hd,hp,hu,hy⟩ := H.init
    exact ⟨by omega, Or.inl ⟨hd,hp,hu,by intro j hj; omega⟩⟩
  | succ t ih =>
    intro ht
    have lt : t < N := ht
    obtain ⟨hy,h⟩ := ih (by omega)
    have hs := H.slow t lt
    have hp := H.ps t lt
    have hu := H.us t lt
    have hL := H.leading t lt
    refine ⟨by omega, ?_⟩
    rcases h with ⟨dz,pz,uz,old⟩|h
    · have hn := H.start t lt dz pz uz
      by_cases eq : b t = c t
      · simp only [ite_eq_left eq] at hn hu
        left
        refine ⟨hn,by omega,by omega,?_⟩
        intro j hj
        by_cases h : j = t
        · exact h ▸ eq
        · exact old j (by omega)
      · simp only [ite_eq_right eq] at hn hu
        right; omega
    · right
      have bound : u (t+1) ≤ u t + y t := by rw [hu]; split <;> omega
      have growth : 16*d t ≤ d (t+1) := by omega
      omega
#print axioms separate
end Interference
