import EightData
/-! Match all 256 subsets, preserving size and number of contained triangles. -/
open OB Finset
namespace EightDeck
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000
abbrev M := Fin 256

def decode (i : M) : Finset V := univ.filter fun v => i.val.testBit v.val
def encode (S : Finset V) := ∑ v ∈ S, 2^v.val
theorem inverse : ∀ i : M, encode (decode i) = i.val := by decide +kernel

noncomputable def bij : M ≃ Finset V :=
  Equiv.ofBijective decode ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j h
    exact Fin.ext ((inverse i).symm.trans ((congrArg encode h).trans (inverse j))), by
      simp [M,V]⟩)

def hits (X : Complex V T) (i : M) :=
  (univ.filter (fun t : T => i.val.testBit (X.a t).val ∧
    i.val.testBit (X.b t).val ∧ i.val.testBit (X.c t).val)).card

theorem hits_eq (X : Complex V T) (i : M) : X.num (decode i) = hits X i := by
  unfold Complex.num Complex.Faces hits
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext t
  simp [Complex.tri,decode,insert_subset_iff]

namespace To2
def forward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 14, 12, 7, 21, 39,
    16, 17, 18, 13, 20, 22, 25, 46, 24, 35, 19, 15, 26, 23, 27, 55,
    32, 33, 34, 28, 36, 37, 44, 29, 40, 49, 38, 30, 41, 45, 54, 62,
    48, 42, 50, 51, 56, 43, 57, 47, 67, 58, 71, 79, 75, 59, 87, 111,
    64, 65, 66, 52, 68, 74, 69, 53, 72, 70, 73, 86, 81, 77, 85, 93,
    80, 84, 88, 78, 76, 83, 101, 91, 82, 102, 92, 109, 60, 31, 110, 63,
    96, 100, 104, 99, 97, 106, 108, 61, 98, 113, 105, 122, 114, 94, 103, 95,
    112, 89, 120, 107, 135, 117, 118, 119, 141, 151, 167, 123, 115, 126, 125, 127,
    128, 129, 130, 131, 132, 134, 137, 153, 136, 152, 162, 154, 133, 90, 156, 188,
    144, 138, 140, 116, 176, 166, 177, 124, 145, 139, 178, 143, 180, 205, 218, 222,
    160, 146, 148, 142, 161, 147, 184, 155, 164, 197, 150, 157, 149, 158, 173, 159,
    193, 163, 169, 174, 198, 181, 179, 183, 170, 203, 213, 187, 229, 215, 231, 191,
    192, 168, 196, 201, 194, 204, 209, 220, 200, 172, 210, 182, 165, 185, 233, 189,
    224, 232, 195, 234, 212, 186, 199, 190, 202, 121, 206, 237, 211, 207, 219, 223,
    208, 228, 216, 214, 225, 217, 241, 243, 226, 227, 230, 221, 236, 246, 238, 254,
    240, 171, 248, 175, 242, 245, 250, 247, 244, 235, 249, 239, 252, 251, 253, 255] : List M).getD i.val 0

def backward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 13, 8, 9, 10, 7, 12, 19, 11, 27,
    16, 17, 18, 26, 20, 14, 21, 29, 24, 22, 28, 30, 35, 39, 43, 93,
    32, 33, 34, 25, 36, 37, 42, 15, 40, 44, 49, 53, 38, 45, 23, 55,
    48, 41, 50, 51, 67, 71, 46, 31, 52, 54, 57, 61, 92, 103, 47, 95,
    64, 65, 66, 56, 68, 70, 73, 58, 72, 74, 69, 60, 84, 77, 83, 59,
    80, 76, 88, 85, 81, 78, 75, 62, 82, 113, 141, 87, 90, 79, 109, 111,
    96, 100, 104, 99, 97, 86, 89, 110, 98, 106, 101, 115, 102, 91, 94, 63,
    112, 105, 108, 124, 147, 117, 118, 119, 114, 217, 107, 123, 151, 126, 125, 127,
    128, 129, 130, 131, 132, 140, 133, 116, 136, 134, 145, 153, 146, 120, 163, 155,
    144, 152, 161, 165, 162, 172, 170, 121, 137, 135, 139, 167, 142, 171, 173, 175,
    160, 164, 138, 177, 168, 204, 149, 122, 193, 178, 184, 241, 201, 174, 179, 243,
    148, 150, 154, 182, 156, 181, 203, 183, 166, 205, 213, 187, 143, 207, 215, 191,
    192, 176, 196, 210, 194, 169, 180, 214, 200, 195, 216, 185, 197, 157, 218, 221,
    224, 198, 202, 220, 212, 186, 227, 189, 226, 229, 158, 222, 199, 235, 159, 223,
    208, 228, 232, 233, 225, 188, 234, 190, 209, 206, 211, 249, 236, 219, 238, 251,
    240, 230, 244, 231, 248, 245, 237, 247, 242, 250, 246, 253, 252, 254, 239, 255] : List M).getD i.val 0

def perm : Equiv.Perm M where
  toFun := forward
  invFun := backward
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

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
end To2

namespace To3
def forward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 14, 8, 9, 10, 21, 12, 7, 22, 29,
    16, 17, 18, 11, 20, 25, 26, 43, 24, 28, 13, 23, 19, 27, 39, 31,
    32, 33, 34, 37, 36, 35, 50, 45, 40, 52, 38, 51, 41, 53, 58, 47,
    48, 42, 44, 54, 49, 30, 60, 59, 56, 78, 90, 103, 99, 61, 94, 63,
    64, 65, 66, 70, 68, 73, 67, 71, 72, 69, 74, 101, 76, 75, 46, 110,
    80, 82, 97, 77, 81, 83, 108, 107, 84, 113, 85, 109, 15, 55, 115, 111,
    96, 100, 112, 86, 88, 92, 102, 79, 98, 105, 135, 117, 106, 87, 158, 123,
    131, 57, 166, 167, 114, 174, 182, 126, 116, 185, 186, 187, 91, 125, 222, 191,
    128, 129, 130, 133, 132, 104, 138, 120, 136, 140, 145, 139, 134, 89, 141, 93,
    144, 137, 146, 150, 148, 142, 147, 121, 152, 153, 149, 122, 156, 118, 143, 95,
    160, 162, 164, 154, 176, 163, 165, 124, 193, 169, 178, 151, 197, 155, 199, 159,
    161, 184, 195, 205, 170, 218, 157, 237, 201, 227, 230, 238, 236, 243, 245, 239,
    192, 196, 168, 172, 200, 177, 180, 173, 208, 204, 198, 171, 228, 179, 241, 175,
    224, 240, 210, 242, 202, 188, 203, 183, 216, 62, 206, 246, 211, 189, 207, 127,
    194, 225, 209, 213, 212, 214, 181, 119, 226, 217, 220, 215, 244, 219, 249, 223,
    232, 229, 248, 190, 234, 250, 221, 247, 233, 231, 252, 254, 235, 251, 253, 255] : List M).getD i.val 0

def backward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 13, 8, 9, 10, 19, 12, 26, 7, 92,
    16, 17, 18, 28, 20, 11, 14, 27, 24, 21, 22, 29, 25, 15, 53, 31,
    32, 33, 34, 37, 36, 35, 42, 30, 40, 44, 49, 23, 50, 39, 78, 47,
    48, 52, 38, 43, 41, 45, 51, 93, 56, 113, 46, 55, 54, 61, 217, 63,
    64, 65, 66, 70, 68, 73, 67, 71, 72, 69, 74, 77, 76, 83, 57, 103,
    80, 84, 81, 85, 88, 90, 99, 109, 100, 141, 58, 124, 101, 143, 62, 159,
    96, 82, 104, 60, 97, 75, 102, 59, 133, 105, 108, 87, 86, 91, 79, 95,
    98, 89, 116, 94, 120, 107, 157, 231, 135, 151, 155, 111, 167, 125, 119, 223,
    128, 129, 130, 112, 132, 131, 140, 106, 136, 145, 134, 139, 137, 142, 149, 158,
    144, 138, 146, 150, 148, 154, 147, 171, 152, 153, 163, 173, 156, 182, 110, 175,
    160, 176, 161, 165, 162, 166, 114, 115, 194, 169, 180, 203, 195, 199, 117, 207,
    164, 197, 170, 205, 198, 230, 118, 215, 177, 121, 122, 123, 213, 221, 243, 127,
    192, 168, 224, 178, 193, 172, 202, 174, 196, 184, 212, 214, 201, 179, 218, 222,
    200, 226, 210, 220, 228, 227, 229, 235, 216, 233, 181, 237, 234, 246, 126, 239,
    208, 225, 232, 185, 204, 241, 186, 249, 240, 248, 244, 252, 188, 183, 187, 191,
    209, 206, 211, 189, 236, 190, 219, 247, 242, 238, 245, 253, 250, 254, 251, 255] : List M).getD i.val 0

def perm : Equiv.Perm M where
  toFun := forward
  invFun := backward
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem compare_all : ∀ i : M, (decode i).card = (decode (forward i)).card ∧
    hits Case1.X i = hits Case3.X (forward i) := by decide +kernel

theorem correspondence : Match Case1.X Case3.X := by
  let e := bij.symm.trans (perm.trans bij)
  have ok (S : Finset V) : S.card = (e S).card ∧ Case1.X.num S = Case3.X.num (e S) := by
    obtain ⟨i,rfl⟩ := bij.surjective S
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (decode i).card = (decode (forward i)).card ∧
      Case1.X.num (decode i) = Case3.X.num (decode (forward i))
    rw [hits_eq,hits_eq]
    exact compare_all i
  have restriction (S : Finset V) : (S.Nonempty ∧ S ≠ univ) ↔
      ((e S).Nonempty ∧ e S ≠ univ) := by
    rw [← Finset.card_pos,← Finset.card_pos,Ne,Ne,← card_eq_iff_eq_univ,
      ← card_eq_iff_eq_univ,(ok S).1]
  exact ⟨e.subtypeEquiv restriction,fun s => ⟨(ok s.val).2,perm_card (ok s.val).1⟩⟩
end To3

namespace To4
def forward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 12, 11, 21, 23,
    16, 17, 18, 13, 20, 22, 25, 29, 24, 26, 19, 15, 38, 27, 45, 47,
    32, 33, 34, 44, 36, 28, 49, 46, 40, 52, 35, 51, 37, 53, 39, 55,
    48, 41, 42, 54, 50, 30, 43, 31, 56, 57, 86, 61, 89, 59, 62, 63,
    64, 65, 66, 69, 68, 70, 67, 60, 72, 73, 76, 90, 82, 71, 58, 93,
    80, 84, 88, 75, 74, 77, 101, 87, 81, 105, 78, 91, 216, 79, 109, 111,
    96, 97, 98, 83, 104, 85, 102, 110, 133, 106, 116, 117, 108, 179, 103, 189,
    100, 92, 99, 107, 113, 115, 118, 95, 141, 121, 124, 119, 181, 215, 125, 191,
    128, 129, 130, 112, 132, 146, 148, 147, 136, 152, 161, 149, 131, 232, 150, 182,
    144, 134, 137, 120, 162, 154, 156, 151, 138, 135, 163, 155, 165, 213, 218, 183,
    160, 140, 145, 139, 164, 153, 166, 157, 168, 177, 169, 167, 114, 173, 143, 219,
    200, 170, 172, 158, 178, 171, 188, 159, 184, 174, 185, 175, 186, 187, 190, 223,
    192, 176, 208, 180, 193, 197, 202, 234, 194, 198, 209, 205, 142, 211, 199, 221,
    196, 195, 201, 203, 210, 214, 217, 237, 204, 94, 220, 207, 229, 238, 243, 247,
    224, 228, 212, 230, 225, 233, 241, 245, 226, 236, 242, 246, 206, 249, 222, 253,
    240, 122, 227, 123, 248, 231, 250, 239, 244, 126, 235, 127, 252, 251, 254, 255] : List M).getD i.val 0

def backward (i : M) : M :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 12, 19, 11, 27,
    16, 17, 18, 26, 20, 14, 21, 15, 24, 22, 25, 29, 37, 23, 53, 55,
    32, 33, 34, 42, 36, 44, 28, 46, 40, 49, 50, 54, 35, 30, 39, 31,
    48, 38, 52, 43, 41, 45, 51, 47, 56, 57, 78, 61, 71, 59, 62, 63,
    64, 65, 66, 70, 68, 67, 69, 77, 72, 73, 84, 83, 74, 85, 90, 93,
    80, 88, 76, 99, 81, 101, 58, 87, 82, 60, 75, 91, 113, 79, 217, 119,
    96, 97, 98, 114, 112, 86, 102, 110, 100, 89, 105, 115, 108, 94, 103, 95,
    131, 116, 172, 117, 106, 107, 118, 123, 147, 121, 241, 243, 122, 126, 249, 251,
    128, 129, 130, 140, 132, 104, 145, 153, 136, 146, 152, 163, 161, 120, 204, 174,
    144, 162, 133, 135, 134, 139, 142, 151, 137, 165, 149, 155, 150, 167, 179, 183,
    160, 138, 148, 154, 164, 156, 166, 171, 168, 170, 177, 181, 178, 173, 185, 187,
    193, 169, 180, 109, 195, 124, 143, 159, 184, 186, 188, 189, 182, 111, 190, 127,
    192, 196, 200, 209, 208, 197, 201, 206, 176, 210, 198, 211, 216, 203, 236, 219,
    194, 202, 212, 205, 226, 157, 213, 125, 92, 214, 158, 175, 218, 207, 238, 191,
    224, 228, 232, 242, 225, 220, 227, 245, 141, 229, 199, 250, 233, 215, 221, 247,
    240, 230, 234, 222, 248, 231, 235, 223, 244, 237, 246, 253, 252, 239, 254, 255] : List M).getD i.val 0

def perm : Equiv.Perm M where
  toFun := forward
  invFun := backward
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem compare_all : ∀ i : M, (decode i).card = (decode (forward i)).card ∧
    hits Case1.X i = hits Case4.X (forward i) := by decide +kernel

theorem correspondence : Match Case1.X Case4.X := by
  let e := bij.symm.trans (perm.trans bij)
  have ok (S : Finset V) : S.card = (e S).card ∧ Case1.X.num S = Case4.X.num (e S) := by
    obtain ⟨i,rfl⟩ := bij.surjective S
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (decode i).card = (decode (forward i)).card ∧
      Case1.X.num (decode i) = Case4.X.num (decode (forward i))
    rw [hits_eq,hits_eq]
    exact compare_all i
  have restriction (S : Finset V) : (S.Nonempty ∧ S ≠ univ) ↔
      ((e S).Nonempty ∧ e S ≠ univ) := by
    rw [← Finset.card_pos,← Finset.card_pos,Ne,Ne,← card_eq_iff_eq_univ,
      ← card_eq_iff_eq_univ,(ok S).1]
  exact ⟨e.subtypeEquiv restriction,fun s => ⟨(ok s.val).2,perm_card (ok s.val).1⟩⟩
end To4

end EightDeck
#print axioms EightDeck.To2.correspondence
#print axioms EightDeck.To3.correspondence
#print axioms EightDeck.To4.correspondence
