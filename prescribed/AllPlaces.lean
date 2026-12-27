import SmallValuations
import LargeValuations

/-! One ordered integer tuple satisfies every local condition.
We include all prime divisors of the nonzero constant. -/
namespace PteEleven
open LargePrimes Finset

abbrev Tuple11 := Fin 11 → ℤ
def spaced (a : Tuple11) (c : ℤ) := ∀ i j, i < j → a i + |c| + 3 < a j
def pattern (m : ℤ) (P : Tuple11 → Prop) :=
  ∃ a : Tuple11, ∀ b : Tuple11, (∀ i, a i ≡ b i [ZMOD m]) → P b

theorem pattern.join {m n : ℤ} {P Q : Tuple11 → Prop} (hm : pattern m P) (hn : pattern n Q)
    (hc : IsCoprime m n) : pattern (m*n) (fun b => P b ∧ Q b) := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  obtain ⟨u,v,e⟩ := hc
  refine ⟨fun i => u*m*b i + v*n*a i,fun t ht => ⟨ha _ (fun i => ?_),hb _ (fun i => ?_)⟩⟩
  · refine Int.ModEq.trans ?_ ((ht i).of_dvd (dvd_mul_right _ _))
    rw [Int.modEq_iff_dvd]
    refine ⟨u*(b i-a i),?_⟩
    linear_combination a i * e
  · refine Int.ModEq.trans ?_ ((ht i).of_dvd (dvd_mul_left _ _))
    rw [Int.modEq_iff_dvd]
    refine ⟨v*(a i-b i),?_⟩
    linear_combination b i * e

theorem pattern.spread {m : ℤ} {P : Tuple11 → Prop} (hp : pattern m P) (hm : 0 < m) (c : ℤ) :
    ∃ a, spaced a c ∧ P a := by
  obtain ⟨b,hb⟩ := hp
  let a : Tuple11 := fun i => b i % m + m*((|c|+5)*i.val)
  refine ⟨a,?_,hb _ (fun i => ?_)⟩
  · intro i j hij
    have hi := Int.emod_lt_of_pos (b i) hm
    have hj := Int.emod_nonneg (b j) hm.ne'
    have hx : (i.val:ℤ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ m*(|c|+5) by positivity)
    unfold a; nlinarith [abs_nonneg c]
  · unfold a
    change b i % m = _ % m
    simp [Int.add_mul_emod_self_left]

def divisors (c : ℤ) := c.natAbs.primeFactors.filter (11 ≤ ·)
def extra (c : ℤ) : ℤ := ∏ p ∈ divisors c, (p:ℤ)
def atPrime (p : ℕ) [Fact p.Prime] (c : ℤ) (b : Tuple11) := splitsAt p (List.ofFn b) c
def bigPlaces (c : ℤ) (b : Tuple11) :=
  ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → (p:ℤ) ∣ c → atPrime p c b

theorem extra_pos (c : ℤ) : 0 < extra c := by
  unfold extra; apply prod_pos
  intro i hi
  have h := (mem_filter.mp hi).2
  positivity

theorem extra_coprime (c : ℤ) {p : ℕ} (hp : p.Prime) (hs : p < 11) (K : ℕ) :
    IsCoprime ((p:ℤ)^K) (extra c) := by
  apply IsCoprime.pow_left
  apply IsCoprime.prod_right
  intro i hi
  obtain ⟨h,hi'⟩ := mem_filter.mp hi
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp h).1).mpr (by omega)

theorem extra_pattern {c : ℤ} (hc : c ≠ 0) : pattern (extra c) (bigPlaces c) := by
  refine ⟨centers,?_⟩
  intro b hb p h hp hd
  have ht : p ∈ divisors c := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨h.out,by simpa using Int.natAbs_dvd_natAbs.mpr hd,by omega⟩,hp⟩
  exact large_lift hp hd b (fun i => (hb i).of_dvd (dvd_prod_of_mem (fun n : ℕ => (n:ℤ)) ht))

def M : ℤ := 422378820864000

theorem all_places {c : ℤ} (h0 : c ≠ 0) (h : M ∣ c) :
    ∃ b : Tuple11, spaced b c ∧ atPrime 2 c b ∧ atPrime 3 c b ∧
      atPrime 5 c b ∧ atPrime 7 c b ∧ bigPlaces c b := by
  have a : pattern (2^19) (atPrime 2 c) := by
    simpa only [pattern,atPrime,GoodAt,Nat.cast_ofNat] using good2 ((show (2:ℤ)^11 ∣ M by decide).trans h)
  have b : pattern (3^9) (atPrime 3 c) := by
    simpa only [pattern,atPrime,GoodAt,Nat.cast_ofNat] using good3 ((show (3:ℤ)^6 ∣ M by decide).trans h)
  have d : pattern (5^7) (atPrime 5 c) := by
    simpa only [pattern,atPrime,GoodAt,Nat.cast_ofNat] using good5 ((show (5:ℤ)^3 ∣ M by decide).trans h)
  have e : pattern (7^3) (atPrime 7 c) := by
    simpa only [pattern,atPrime,GoodAt,Nat.cast_ofNat] using good7 ((show (7:ℤ)^2 ∣ M by decide).trans h)
  have co (p : ℕ) (hp : p.Prime) (hs : p < 11) (K : ℕ) := extra_coprime c hp hs K
  have e' := e.join (extra_pattern h0) (by exact_mod_cast co 7 (by decide) (by decide) 3)
  have d' := d.join e' (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (by exact_mod_cast co 5 (by decide) (by decide) 7))
  have b' := b.join d' (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (by exact_mod_cast co 3 (by decide) (by decide) 9)))
  have a' := a.join b' (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (IsCoprime.mul_right
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) (by exact_mod_cast co 2 (by decide) (by decide) 19))))
  exact a'.spread (by have := extra_pos c; positivity) c
end PteEleven
#print axioms PteEleven.all_places
