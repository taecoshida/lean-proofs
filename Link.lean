module
public import Geo
@[expose] public section

open Finset HomotopyTypes
namespace N.Frame
variable {n r L : ℕ} (P : Frame n r L) {H : Type} [AddCommGroup H] {g : Face n → H}
def wt (t j : ℕ) : ℤ :=
  ∑ v ∈ P.F (t+1), if (P.F (t+1)).erase v = P.B j then incidence v (P.B j) else 0
lemma unit (t j : ℕ) : P.wt t j = 0 ∨ P.wt t j = 1 ∨ P.wt t j = -1 := by
  by_cases h : ∃ v ∈ P.F (t+1), (P.F (t+1)).erase v = P.B j
  · obtain ⟨v,hv,he⟩ := h
    unfold wt
    rw [sum_eq_single_of_mem v hv,ite_eq_left he]
    · right
      unfold incidence
      generalize ((P.B j).filter (· < v)).card = k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]
    · intro w hw ne
      rw [ite_eq_right]
      intro eq
      have hm : w ∈ (P.F (t+1)).erase v := mem_erase.mpr ⟨ne,hw⟩
      rw [he,← eq] at hm
      exact notMem_erase _ _ hm
  · left
    exact sum_eq_zero fun v hv => ite_eq_right (fun he => h ⟨v,hv,he⟩)
lemma access {t j} (ht : t < L) (hj : j ≤ L) (sub : P.B j ⊆ P.F (t+1)) :
    P.wt t j = 1 ∨ P.wt t j = -1 := by
  have fc := P.fc (show t+1 ≤ L from ht)
  have bc := P.bc hj
  obtain ⟨v,hv,hjv⟩ := exists_mem_notMem_of_card_lt_card
    (show (P.B j).card < (P.F (t+1)).card by omega)
  have he : (P.F (t+1)).erase v = P.B j :=
    (eq_of_subset_of_card_le (subset_erase.mpr ⟨sub,hjv⟩)
       (by rw [card_erase_of_mem hv]; omega)).symm
  apply (P.unit t j).resolve_left
  unfold wt
  rw [sum_eq_single_of_mem v hv,ite_eq_left he]
  · unfold incidence; exact pow_ne_zero _ (by decide)
  · intro w hw ne
    rw [ite_eq_right]
    intro eq
    have hm : w ∈ (P.F (t+1)).erase v := mem_erase.mpr ⟨ne,hw⟩
    rw [he,← eq] at hm
    exact notMem_erase _ _ hm
lemma link (h : P.Support g) {t : ℕ} (ht : t < L) {e : Edge} (he : e.1 < e.2) :
    facetSum g (P.face (P.F (t+1)) e) =
    ∑ j ∈ range (t+2), P.wt t j • g (P.face (P.B j) e) := by
  have hu := P.fs (show t+1 ≤ L from ht)
  have hc := P.fc (show t+1 ≤ L from ht)
  let A := P.F (t+1)
  have e1 := P.mono he
  have n1 : P.w e.1 ∉ insert (P.w e.2) A := by simp [A,e1.ne,P.no hu]
  have n2 : P.w e.2 ∉ A := P.no hu _
  have kill (b : V) : g (insert (P.w b) A) = 0 := by
    apply P.vanish h
    have eq : insert (P.w b) A ∩ P.U = A := by
      ext v
      simp only [mem_inter,mem_insert]
      have d : v ∈ A → v ∈ P.U := fun m => hu m
      have := P.no (Subset.refl P.U) b
      grind
    rw [eq]; change A.card ≠ r; exact hc ▸ (by omega : r+1 ≠ r)
  change facetSum g (insert (P.w e.1) (insert (P.w e.2) A)) = _
  rw [facetSum,sum_insert n1,sum_insert n2,erase_insert n1,erase_insert_of_ne e1.ne,erase_insert n2,
    kill,kill,smul_zero,smul_zero,zero_add,zero_add]
  simp only [wt,Finset.sum_smul]
  rw [sum_comm (s := range (t+2))]
  apply sum_congr rfl
  intro v hv
  have le (b : V) : P.w b < v := P.high v (hu hv) b
  have m : A.erase v ⊆ P.U := (erase_subset _ _).trans hu
  rw [erase_insert_of_ne (le _).ne,erase_insert_of_ne (le _).ne,
      incidence_insert (by simp [e1.ne,P.no m]),incidence_insert (P.no m _),
      ite_eq_left (le _),ite_eq_left (le _),neg_one_mul,neg_one_mul,neg_neg]
  change incidence v (A.erase v) • g (P.face (A.erase v) e) =
    ∑ j ∈ range (t+2), (if A.erase v = P.B j then incidence v (P.B j) else (0:ℤ)) • _
  by_cases hx : ∃ j ≤ L, A.erase v = P.B j
  · obtain ⟨j,hj,eq⟩ := hx
    have hj' : j < t+2 := by
      by_contra! hh
      exact P.path.later (t+1) j (by omega) (by omega) (by rw [← eq]; exact erase_subset _ _)
    rw [sum_eq_single_of_mem j (mem_range.mpr hj'),ite_eq_left eq,eq]
    intro i hi ne
    have ij : i ≤ L := by have := mem_range.mp hi; omega
    rw [ite_eq_right (fun u => ne (P.binj ij hj (u.symm.trans eq))),zero_smul]
  · have z : g (P.face (A.erase v) e) = 0 := by
      by_contra nz
      obtain ⟨i,hi,f,hf,eq⟩ := h _ nz
      exact hx ⟨i,hi,(P.uniq m (P.bs hi) he hf eq).1⟩
    rw [z,smul_zero]
    symm
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (fun eq => hx ⟨i,by omega,eq⟩),zero_smul]
end N.Frame
