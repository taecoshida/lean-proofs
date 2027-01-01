module
public import Geometry
@[expose] public section

noncomputable section
namespace OB.Sites
open Finset
/-- The public vertices used by the short layout. The two distinguished
vertices are the root and center. Tags 0,1,2 denote c,z,d respectively. -/
abbrev ShortP (k h : ℕ) := Bool ⊕ ((Fin k × Fin 3) ⊕ Fin h)
abbrev Short (k h : ℕ) := Switch.Site (ShortP k h) (Fin k)

theorem short_budget {k n : ℕ} (hn : 5*k+2 ≤ n) :
    Fintype.card (Short k (n-(5*k+2))) = n := by
  simp [Short,ShortP,Switch.Site]; omega

def rot {k : ℕ} (hk : 4 ≤ k) (c : ℕ) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i : Fin k => (⟨(i.val+c)%k,Nat.mod_lt _ (by omega)⟩ : Fin k))
    (Finite.injective_iff_bijective.mp (by
      intro i j e
      apply Fin.ext
      have h : (i.val+c)%k = (j.val+c)%k := congrArg Fin.val e
      exact Packing.offset c i.isLt j.isLt (by simpa [Nat.add_comm c] using h)))

/-- In the cyclic list of triples the d tags undergo a rotation. -/
def rim {k : ℕ} (hk : 4 ≤ k) : Equiv.Perm (Fin k × Fin 3) where
  toFun x := (if x.2 = 2 then rot hk 3 x.1 else x.1,x.2)
  invFun x := (if x.2 = 2 then (rot hk 3).symm x.1 else x.1,x.2)
  left_inv x := by rcases x with ⟨i,r⟩; by_cases h : r = 2 <;> simp [h]
  right_inv x := by rcases x with ⟨i,r⟩; by_cases h : r = 2 <;> simp [h]

/-- A live z_i--d_j edge has j=i or j=i+2. Difference 1
is reserved by the bridge. The short rim uses difference 3. -/
theorem zd {k : ℕ} (hk : 4 ≤ k) (i : Fin k) (a : ℕ) (ha : a ≤ 2) :
    rot hk 3 i ≠ rot hk a i := by
  intro e
  have h : (i.val+3)%k = (i.val+a)%k := congrArg Fin.val e
  have := Packing.offset i.val (by omega) (by omega) h
  omega

/-- The d_{i+3}--c_{i+1} rim edge is neither in one digit nor
in consecutive digits in either direction. -/
theorem dc {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    rot hk 3 i ≠ rot hk 1 i ∧ rot hk 3 i ≠ rot hk 1 (rot hk 1 i) ∧
    rot hk 1 (rot hk 3 i) ≠ rot hk 1 i := by
  refine ⟨zd hk i 1 (by decide),?_,?_⟩
  · have eq : rot hk 1 (rot hk 1 i) = rot hk 2 i := by
      apply Fin.ext
      change ((i.val+1)%k + 1)%k = (i.val+2)%k
      rw [Nat.mod_add_mod]
    rw [eq]
    exact zd hk i 2 (by decide)
  · intro eq
    have e := (rot hk 1).injective eq
    have z : rot hk 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact zd hk i 0 (by decide) (e.trans z.symm)

abbrev Digits {I : Type} (k : I → ℕ) := Σ i, Fin (k i)
abbrev Extra (I : Type) := {t : I × I // t.1 ≠ t.2} × Fin 6
/-- For V the six public places of a digit are c,d,z,w and the left
and right copies of a shared port. All spacer slots are explicit. -/
abbrev LongP {I A : Type} [Fintype I] [Fintype A] (k : I → ℕ) (h : ℕ) :=
  Unit ⊕ (I ⊕ ((Digits k × Fin 6) ⊕ (A ⊕ Fin (6*(∑ i, k i) + Fintype.card A + h))))
abbrev Long {I A : Type} [Fintype I] [Fintype A] (k : I → ℕ) (h : ℕ) :=
  Switch.Site (LongP (A := A) k h) (Digits k)

theorem digit_count {I : Type} [Fintype I] (k : I → ℕ) :
    Fintype.card (Digits k) = ∑ i, k i := by simp [Digits,Fintype.card_sigma]

theorem long_budget {I A : Type} [Fintype I] [Fintype A] (k : I → ℕ) (h : ℕ) :
    Fintype.card (Long (A := A) k h) =
    1 + Fintype.card I + 14*(∑ i, k i) + 2*Fintype.card A + h := by
  simp [Long,LongP,Switch.Site]; ring

theorem six_count (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Extra I) = 6*Fintype.card I*(Fintype.card I-1) := by
  have e : (univ : Finset (I × I)).filter (fun t => t.1 ≠ t.2) =
      (univ : Finset I).offDiag := by ext; simp
  unfold Extra
  rw [Fintype.card_prod,Fintype.card_subtype,e,offDiag_card,card_univ,
    Fintype.card_fin,← Nat.mul_sub_one]
  ring

theorem linear_aux {s : ℕ} (hs : 1 ≤ s) :
    ∃ h, Fintype.card (Fin 3 × Packing.Points h) = 3*m s ∧
    ∃ (masks : Fin s ↪ Packing.Vec h) (p : Fin s × Fin s → Finset (Packing.Points h)),
      Packing.Valid Prod.snd (fun t => Packing.omitSet (masks t.1) \
        Packing.omitSet (masks t.2)) (Packing.Jobs s) p := by
  have low := (m_spec s).1
  unfold m at *
  cases he : seed s with
  | zero => rw [he,pow_zero] at low; omega
  | succ h =>
    rw [he] at low
    obtain ⟨mask,p,card,q⟩ := Packing.schedule h s low
    exact ⟨h,by rw [Fintype.card_prod,Fintype.card_fin,card],mask,p,q⟩

theorem sites {I : Type} [Fintype I] [Nonempty I] (k : I → ℕ) {n : ℕ}
    (hn : cost (Fintype.card I) (∑ i, k i) ≤ n) :
    ∃ (A : Type) (_ : Fintype A) (padding : ℕ),
    Fintype.card (Long (A := A) k padding) = n ∧
    (Fintype.card A = 6*Fintype.card I*(Fintype.card I-1) ∨ Fintype.card A = 3*m (Fintype.card I)) := by
  classical
  let s := Fintype.card I
  let N := cost s (∑ i, k i)
  have a : N + (n-N) = n := Nat.add_sub_of_le hn
  unfold N cost at a
  rcases le_total (12*s*(s-1)) (6*m s) with l|l
  · rw [min_eq_left l] at a
    refine ⟨Extra I,inferInstance,n-N,?_,Or.inl (six_count I)⟩
    rw [long_budget,six_count,show 2*(6*Fintype.card I*(Fintype.card I-1)) =
      12*s*(s-1) by unfold s; ring]
    unfold N cost; rw [min_eq_left l]
    exact a
  · rw [min_eq_right l] at a
    obtain ⟨h,card,_⟩ := linear_aux (s := s) Fintype.card_pos
    refine ⟨Fin 3 × Packing.Points h,inferInstance,n-N,?_,Or.inr card⟩
    rw [long_budget,card,show 2*(3*m s) = 6*m s by ring]
    unfold N cost; rw [min_eq_right l]
    exact a
end OB.Sites
