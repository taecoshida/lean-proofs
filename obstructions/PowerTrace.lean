import LargePrimeWitnesses

/-! Power sums of the two multisets, in arbitrary characteristic.
The numerator of the weighted logarithmic derivative has degree below
the number of roots, even when they repeat. -/
namespace PteEleven
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R]

def moment (S : Multiset R) (k : ℕ) := (S.map (fun x => x^k)).sum
def numer (S : Multiset R) : ℕ → R[X]
  | 0 => derivative (rootPoly S)
  | k+1 => X * numer S k - C (moment S k) * rootPoly S

@[simp] theorem moment_zero (S : Multiset R) : moment S 0 = S.card := by simp [moment]

theorem numer_cons (a : R) (S : Multiset R) (k : ℕ) :
    numer (a ::ₘ S) k = C (a^k) * rootPoly S + (X-C a) * numer S k := by
  induction k with
  | zero => simp [numer,derivative_mul]
  | succ k ih =>
    have h : moment (a ::ₘ S) k = a^k + moment S k := by simp [moment]
    rw [numer,ih,h,rootPoly_cons,numer,pow_succ,map_add,map_mul]
    ring

@[simp] theorem numer_empty (k : ℕ) : numer (0 : Multiset R) k = 0 := by
  induction k with
  | zero => simp [numer]
  | succ k ih => simp [numer,ih,moment]

variable [Nontrivial R]

theorem numer_degree (S : Multiset R) (k : ℕ) (h : 0 < S.card) :
    (numer S k).natDegree < S.card := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons a T ih =>
    rw [numer_cons,Multiset.card_cons]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [rootPoly_natDegree]; omega)
    · by_cases he : T = 0
      · simp [he]
      have ht := ih (by simpa using (Multiset.card_pos.mpr he))
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_sub_C]; omega

theorem moments {S T : Multiset R} {c : R} (hS : S.card = 11) (hT : T.card = 11)
    (e : rootPoly S - rootPoly T = C c) :
    (∀ k : ℕ, k < 11 → moment S k = moment T k) ∧ moment S 11 - moment T 11 = -11*c := by
  let D (k : ℕ) := numer S k - numer T k
  have hd : D 0 = 0 := by simp only [D,numer,← derivative_sub,e,derivative_C]
  have recu : ∀ k, D (k+1) = X*D k - C (moment S k * c) -
      C (moment S k - moment T k)*rootPoly T := by
    intro k
    unfold D
    rw [numer,numer,map_mul,map_sub,← e]; ring
  have aux : ∀ k, moment S k - moment T k = (D k).coeff 10 := by
    intro k
    have hs := numer_degree S (k+1) (by omega)
    have ht := numer_degree T (k+1) (by omega)
    have hh : (D (k+1)).coeff 11 = 0 := by
      simp only [D,coeff_sub,coeff_eq_zero_of_natDegree_lt (show (numer S (k+1)).natDegree < 11 by omega),
        coeff_eq_zero_of_natDegree_lt (show (numer T (k+1)).natDegree < 11 by omega),sub_zero]
    have hl := (rootPoly_monic T).coeff_natDegree
    rw [rootPoly_natDegree,hT] at hl
    rw [recu,coeff_sub,coeff_sub,show (11:ℕ)=10+1 by rfl,coeff_X_mul,coeff_C_mul,coeff_C,
      ite_eq_right (by decide),sub_zero,show (10:ℕ)+1=11 by rfl,hl,mul_one] at hh
    exact (sub_eq_zero.mp hh).symm
  have top : ∀ k : ℕ, k ≤ 11 → ∀ i, k ≤ i → (D k).coeff i = 0 := by
    intro k
    induction k with
    | zero => simp [hd]
    | succ k ih =>
      intro hk i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [recu,aux,ih (by omega) 10 (by omega),map_zero,zero_mul,sub_zero,coeff_sub,
        coeff_X_mul,coeff_C,ite_eq_right (by omega),ih (by omega) j (by omega),sub_zero]
  have low : ∀ k, k < 11 → moment S k = moment T k := by
    intro k hk; exact sub_eq_zero.mp ((aux k).trans (top k (by omega) 10 (by omega)))
  have diag : ∀ k : ℕ, k ≤ 10 → (D (k+1)).coeff k = -11*c := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [recu 0,hd,low 0 (by decide)]
      simp [moment_zero,hT,neg_mul]
    | succ k ih =>
      intro hk
      rw [recu (k+1),low (k+1) (by omega),sub_self,map_zero,zero_mul,sub_zero,
        coeff_sub,coeff_X_mul,coeff_C,ite_eq_right (by omega),sub_zero,ih (by omega)]
  exact ⟨low,(aux _).trans (diag 10 le_rfl)⟩

end
end PteEleven
#print axioms PteEleven.moments
