module
public import CyclicWidths
@[expose] public section

/-! The h-th largest invariant factor is divisible by p^(t+1)
exactly when the width of the t-th layer exceeds h (zero-based). -/
open Finset Layers
namespace SingleSlot
noncomputable section
variable {l : ℕ}

def split_first (m : Fin (l+1) → ℕ) :
    (∀ i, ZMod (m i)) ≃+ ZMod (m 0) × (∀ j : Fin l, ZMod (m j.succ)) where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cases (motive := fun i => ZMod (m i)) x.1 x.2
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv x := by ext <;> simp
  map_add' _ _ := rfl

theorem count (p t : ℕ) [Fact p.Prime] (m : Fin l → ℕ) (hm : ∀ i, 0 < m i) :
    width p (∀ i, ZMod (m i)) t = ∑ i, if p^(t+1) ∣ m i then 1 else 0 := by
  induction l with
  | zero => rw [trivial_width]; simp
  | succ l ih =>
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    have : ∀ j : Fin l, NeZero (m j.succ) := fun j => ⟨(hm j.succ).ne'⟩
    rw [width_equiv p (split_first m),width_prod,cyclic_width,Fin.sum_univ_succ,add_comm]
    rw [ih (fun i => m i.succ) (fun i => hm i.succ)]

theorem indexed {m : Fin l → ℕ} (h : Chain m) {G : Type} [AddCommGroup G]
    (e : G ≃+ (∀ i, ZMod (m i))) (p : Nat.Primes) (t : ℕ) (i : Fin l) :
    p.val^(t+1) ∣ m i ↔ i.val < profile G p t := by
  have : Fact p.val.Prime := ⟨p.property⟩
  change _ ↔ i.val < width p.val G t
  rw [width_equiv _ e,count _ _ _ h.1,← card_filter]
  constructor
  · intro hd
    have hl : Iic i ⊆ univ.filter (fun j => p.val^(t+1) ∣ m j) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,hd.trans (h.2 j i (mem_Iic.mp hj))⟩
    have hh := card_le_card hl
    rw [Fin.card_Iic] at hh
    exact Nat.lt_of_succ_le hh
  · intro hw
    by_contra hn
    have hl : univ.filter (fun j => p.val^(t+1) ∣ m j) ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge (fun hij => hn ((mem_filter.mp hj).2.trans (h.2 i j hij))))
    rw [← Fin.card_Iio i] at hw
    exact hw.not_ge (card_le_card hl)

theorem compare {m n : Fin l → ℕ} (hm : Chain m) (hn : Chain n)
    {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : G ≃+ (∀ i, ZMod (m i))) (h : H ≃+ (∀ i, ZMod (n i)))
    {k : ℕ} (he : ∀ p t, profile G p t ≤ profile H p t + k)
    (i j : Fin l) (hi : j.val + k ≤ i.val) : m i ∣ n j := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  rintro p (_|t) hp hd
  · simp
  · let q : Nat.Primes := ⟨p,hp⟩
    have ht := (indexed hm g q t i).mp hd
    apply (indexed hn h q t j).mpr
    have := he q t
    omega
end
end SingleSlot
#print axioms SingleSlot.indexed
#print axioms SingleSlot.compare
