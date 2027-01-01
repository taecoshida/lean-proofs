module
public import Pairing
@[expose] public section

/-! Ordered comparison on an arbitrary finite product with one independent
auxiliary coordinate. Scales are indexed by any finite type. -/
open Finset
namespace Ordered
noncomputable section
variable {n : ℕ} {B U K : Type} [Fintype B] [Fintype U] [Fintype K]
    (p : Fin n → Prob B) (q : Prob U)

theorem split_sum {f : Obs n B U} (hf : plain f) (a : Fin n → Obs n B U)
    (b : K → Fin n → Obs n B U) (hs : ∀ i, 1 - a i = ∑ k, b k i) :
    E p q (center p q f * ∑ i, a i * diff p f i) =
      variance p q f - ∑ k, E p q (center p q f * error p f (b k)) := by
  have he : (∑ i, a i * diff p f i) + ∑ k, error p f (b k) = center p q f := by
    unfold error
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (k : K) (i : Fin n) => b k i * diff p f i),
      ← sum_add_distrib,← telescope p q hf]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← hs,← add_mul,add_sub_cancel,one_mul]
  rw [← map_sum,← mul_sum,variance,← map_sub,← mul_sub,← eq_sub_iff_add_eq.mpr he]

theorem ordered {C : K → Type} [∀ k, Fintype (C k)] (colors : ∀ k, Fin n → C k)
    (a : Fin n → Obs n B U) (b : K → Fin n → Obs n B U) (ε : K → ℝ)
    (ha : ∀ i, bit (a i)) (hb : ∀ k, localRule (colors k) (b k))
    (hs : ∀ i, 1 - a i = ∑ k, b k i)
    (hn : ∀ k, 0 ≤ ε k) (he : ∀ k i, E p q (b k i) ≤ ε k)
    (hd : (∑ k, Real.sqrt (Fintype.card (C k) * ε k)) < 1)
    (f : Obs n B U) (hf : plain f) :
    (1 - ∑ k, Real.sqrt (Fintype.card (C k) * ε k))^2 * variance p q f ≤ energy p q a f := by
  let δ := ∑ k, Real.sqrt (Fintype.card (C k) * ε k)
  have hδ : 0 < 1-δ := sub_pos.mpr hd
  have haz (i : Fin n) : blind i (a i) := by
    have ho : blind i (1 : Obs n B U) := fun _ _ => rfl
    have heq : a i = 1 - ∑ k, b k i := by rw [← hs,sub_sub_cancel]
    rw [heq]
    exact ho.sub (blind_sum fun k => (hb k).2.1 i i le_rfl)
  have hh : ∑ k, E p q (center p q f * error p f (b k)) ≤ δ * variance p q f := by
    unfold δ
    rw [sum_mul]
    exact sum_le_sum fun k _ => color_pair p q (colors k) (b k) (hb k) (hn k) (he k) hf
  have hl := paired_sum p q hf haz ha (1-δ)
  rw [split_sum p q hf a b hs] at hl
  change (1-δ)^2 * variance p q f ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left hh hδ.le]

open PinnedSource
def penalty (d : ℕ) (k : K → ℕ) (ε : K → ℝ) :=
  ∑ j, Real.sqrt ((((6*k j+1)^d + (3*k j+1)^d : ℕ) : ℝ) * ε j)

theorem ordered_lattice {d : ℕ} (x : Fin n ↪ Site d) (k : K → ℕ)
    (a : Fin n → Obs n B U) (b : K → Fin n → Obs n B U) (ε : K → ℝ)
    (ha : ∀ i, bit (a i)) (hb : ∀ j i, bit (b j i))
    (hl : ∀ j i r, (¬r < i ∨ (¬near (x r) 0 (k j) ∧ ¬near (x r) (x i) (k j))) →
      blind r (b j i))
    (hs : ∀ i, 1 - a i = ∑ j, b j i)
    (hn : ∀ j, 0 ≤ ε j) (he : ∀ j i, E p q (b j i) ≤ ε j)
    (hd : penalty d k ε < 1) (f : Obs n B U) (hf : plain f) :
    (1 - penalty d k ε)^2 * variance p q f ≤ energy p q a f := by
  have hh := ordered p q (C:=fun j => Palette d (k j))
    (fun j i => color (k j) (x i)) a b ε ha (fun j => lattice_rule x _ (hb j) (hl j)) hs hn he
  simp only [palette_size] at hh
  exact hh hd f hf
end
end Ordered
#print axioms Ordered.ordered
#print axioms Ordered.ordered_lattice
