module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

namespace Path
variable {α : Type} [DecidableEq α]
structure Good (S : Finset α) (r L : ℕ) (E F : ℕ → Finset α) : Prop where
  pairs : ∀ i, i < L → E i ⊆ F i ∧ F i ⊆ S ∧ (E i).card = r ∧ (F i).card = r+1
  link : ∀ i, i+1 < L → E i ⊆ F (i+1)
  later : ∀ i j, i < j → j < L → ¬ E j ⊆ F i

theorem lists (m : ℕ) (S Q : Finset α) (r : ℕ) (size : S.card = m+1) (sub : Q ⊆ S)
    (hq : Q.card = r+1) :
    ∃ E F, F 0 = Q ∧ Good S r (m.choose r) E F := by
  induction m generalizing S Q r with
  | zero =>
    have : r = 0 := by have := Finset.card_le_card sub; omega
    subst r
    exact ⟨fun _ => ∅,fun _ => Q,rfl,fun _ _ => ⟨Finset.empty_subset _,sub,rfl,hq⟩,fun _ h => by simp at h,fun _ _ h g => by simp at g; omega⟩
  | succ m ih =>
    have rle := Finset.card_le_card sub
    rw [size,hq] at rle
    by_cases base : r = 0 ∨ r = S.card-1
    · have one : (S.card-1).choose r = 1 := by rcases base with h|h <;> simp [h]
      rw [size] at one
      simp only [Nat.add_sub_cancel] at one
      rw [one]
      obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq (s := Q) (show r ≤ Q.card by omega)
      exact ⟨fun _ => A,fun _ => Q,rfl,fun _ _ => ⟨hA,sub,ha,hq⟩,
        fun _ h => by omega,fun _ _ h g => by omega⟩
    obtain ⟨v,vs,vq⟩ := Finset.exists_mem_notMem_of_card_lt_card (show Q.card < S.card by omega)
    let U := S.erase v
    have us : U.card = m+1 := by simp [U,Finset.card_erase_of_mem vs,size]
    have qu : Q ⊆ U := Finset.subset_erase.mpr ⟨sub,vq⟩
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨A,B,b0,l⟩ := ih U Q (r+1) us qu hq
      let a := m.choose (r+1)
      have ha : 0 < a := Nat.choose_pos (by omega)
      obtain ⟨ab,bu,ac,_⟩ := l.pairs (a-1) (by omega)
      obtain ⟨C,D,d0,g⟩ := ih U (A (a-1)) r us (ab.trans bu) ac
      let join (f h : ℕ → Finset α) := fun i => if i < a then f i else insert v (h (i-a))
      have aux (t : Finset α) (ht : t ⊆ U) : v ∉ t :=
        fun h => Finset.notMem_erase v S (ht h)
      have uu : U ⊆ S := Finset.erase_subset _ _
      rw [Nat.choose_succ_succ, Nat.add_comm (m.choose r)]
      change ∃ E F, F 0 = Q ∧ Good S (r+1) (a + m.choose r) E F
      refine ⟨join A C,join B D,by simp [join,ha,b0],?_,?_,?_⟩
      · intro i hi
        unfold join
        by_cases e : i < a
        · simp only [ite_eq_left e]
          obtain ⟨h,k,f,j⟩ := l.pairs i e
          exact ⟨h,k.trans uu,f,j⟩
        · simp only [ite_eq_right e]
          obtain ⟨h,k,f,j⟩ := g.pairs (i-a) (by omega)
          exact ⟨Finset.insert_subset_insert v h,Finset.insert_subset vs (k.trans uu),
            by rw [Finset.card_insert_of_notMem (aux _ (h.trans k)),f],
            by rw [Finset.card_insert_of_notMem (aux _ k),j]⟩
      · intro i hi
        unfold join
        by_cases e : i+1 < a
        · rw [ite_eq_left (show i < a by omega),ite_eq_left e]; exact l.link i e
        rw [ite_eq_right e]
        by_cases f : i < a
        · rw [ite_eq_left f,show i+1-a=0 by omega,d0,show a-1=i by omega]
          exact Finset.subset_insert _ _
        rw [ite_eq_right f,show i+1-a=i-a+1 by omega]
        exact Finset.insert_subset_insert v (g.link (i-a) (by omega))
      · intro i j h k
        unfold join
        by_cases e : j < a
        · rw [ite_eq_left e,ite_eq_left (show i < a by omega)]; exact l.later i j h e
        rw [ite_eq_right e]
        by_cases f : i < a
        · rw [ite_eq_left f]
          exact fun he => aux _ (l.pairs i f).2.1 (he (Finset.mem_insert_self _ _))
        rw [ite_eq_right f]
        intro he
        apply g.later (i-a) (j-a) (by omega) (by omega)
        obtain ⟨hj,kj,_,_⟩ := g.pairs (j-a) (by omega)
        intro w hw
        rcases Finset.mem_insert.mp (he (Finset.mem_insert_of_mem hw)) with eq|hw'
        · subst w; exact (aux _ (hj.trans kj) hw).elim
        exact hw'
#print axioms lists
end Path
