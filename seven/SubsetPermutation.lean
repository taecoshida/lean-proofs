import SevenData
/-! Match all 128 subsets, preserving size and number of contained triangles. -/
open OB Finset
namespace SevenDeck
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
abbrev M := Fin 128

def decode (i : M) : Finset V := univ.filter fun v => i.val.testBit v.val
def encode (S : Finset V) := ∑ v ∈ S, 2^v.val
theorem inverse : ∀ i : M, encode (decode i) = i.val := by decide +kernel

noncomputable def bij : M ≃ Finset V :=
  Equiv.ofBijective decode ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j h
    exact Fin.ext ((inverse i).symm.trans ((congrArg encode h).trans (inverse j))), by
      simp [M,V]⟩)

def forward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7, 12, 14, 13, 15,
    16, 17, 18, 19, 20, 22, 21, 30, 24, 25, 26, 39, 28, 46, 29, 31,
    32, 33, 34, 37, 36, 35, 38, 27, 40, 42, 49, 51, 41, 54, 43, 59,
    48, 52, 44, 23, 50, 57, 58, 47, 67, 77, 53, 61, 60, 91, 79, 95,
    64, 65, 66, 69, 68, 70, 56, 71, 72, 73, 74, 78, 76, 75, 83, 103,
    80, 81, 82, 85, 100, 86, 102, 107, 84, 89, 90, 55, 108, 109, 93, 111,
    96, 88, 104, 92, 97, 99, 101, 110, 98, 105, 106, 62, 45, 87, 94, 63,
    112, 113, 116, 115, 114, 121, 117, 119, 120, 118, 124, 123, 122, 126, 125, 127] : List M).getD i.val 0

def backward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7, 12, 14, 13, 15,
    16, 17, 18, 19, 20, 22, 21, 51, 24, 25, 26, 39, 28, 30, 23, 31,
    32, 33, 34, 37, 36, 35, 38, 27, 40, 44, 41, 46, 50, 108, 29, 55,
    48, 42, 52, 43, 49, 58, 45, 91, 70, 53, 54, 47, 60, 59, 107, 111,
    64, 65, 66, 56, 68, 67, 69, 71, 72, 73, 74, 77, 76, 57, 75, 62,
    80, 81, 82, 78, 88, 83, 85, 109, 97, 89, 90, 61, 99, 94, 110, 63,
    96, 100, 104, 101, 84, 102, 86, 79, 98, 105, 106, 87, 92, 93, 103, 95,
    112, 113, 116, 115, 114, 118, 121, 119, 120, 117, 124, 123, 122, 126, 125, 127] : List M).getD i.val 0

def perm : Equiv.Perm M where
  toFun := forward
  invFun := backward
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def hits (X : Complex V T) (i : M) :=
  (univ.filter (fun t : T => i.val.testBit (X.a t).val ∧
    i.val.testBit (X.b t).val ∧ i.val.testBit (X.c t).val)).card

theorem hits_eq (X : Complex V T) (i : M) : X.num (decode i) = hits X i := by
  unfold Complex.num Complex.Faces hits
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext t
  simp [Complex.tri,decode,insert_subset_iff]

theorem compare_all : ∀ i : M, (decode i).card = (decode (forward i)).card ∧
    hits Case1.X i = hits Case2.X (forward i) := by decide +kernel

theorem correspondence : Match Case1.X Case2.X := by
  let e := bij.symm.trans (perm.trans bij)
  have ok (S : Finset V) : S.card = (e S).card ∧ Case1.X.num S = Case2.X.num (e S) := by
    obtain ⟨i,rfl⟩ := bij.surjective S
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (decode i).card = (decode (forward i)).card ∧
      Case1.X.num (decode i) = Case2.X.num (decode (forward i))
    rw [hits_eq,hits_eq]
    exact compare_all i
  have restriction (S : Finset V) : (S.Nonempty ∧ S ≠ univ) ↔
      ((e S).Nonempty ∧ e S ≠ univ) := by
    rw [← Finset.card_pos,← Finset.card_pos,Ne,Ne,← card_eq_iff_eq_univ,
      ← card_eq_iff_eq_univ,(ok S).1]
  exact ⟨e.subtypeEquiv restriction,fun s => ⟨(ok s.val).2,perm_card (ok s.val).1⟩⟩
end SevenDeck
#print axioms SevenDeck.correspondence
