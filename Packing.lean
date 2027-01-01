module
public import Base
@[expose] public section

namespace OB.Packing
open Finset

theorem offset {n a b : ℕ} (t : ℕ) (ha : a < n) (hb : b < n)
    (e : (t+a)%n = (t+b)%n) : a = b :=
  (Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) (show t+a ≡ t+b [MOD n] from e)).eq_of_lt_of_lt ha hb

theorem short {k : ℕ} (hk : 4 ≤ k) (i : ℕ) :
    (∀ a b, a ≤ 3 → b ≤ 3 → (i+a)%k = (i+b)%k → a = b) ∧
    (i+3)%k ≠ (i+1)%k ∧ (i+3)%k ≠ (i+2)%k ∧ (i+3)%k ≠ i%k := by
  refine ⟨fun a b ha hb => offset i (by omega) (by omega),?_,?_,?_⟩
  · intro h; have := offset i (by omega) (by omega) h; omega
  · intro h; have := offset i (by omega) (by omega) h; omega
  · intro h
    have e := offset (n := k) (a := 3) (b := 0) i (by omega) (by omega) h
    omega

theorem latin {s B : ℕ} (le : s ≤ B) :
    (∀ t : Fin B, Function.Injective (fun i : Fin s => (t.val + i.val)%B)) ∧
    (∀ i : Fin s, Function.Injective (fun t : Fin B => (t.val + i.val)%B)) := by
  constructor
  · exact fun t a b h => Fin.ext (offset t.val (lt_of_lt_of_le a.isLt le)
      (lt_of_lt_of_le b.isLt le) h)
  · intro i a b h
    exact Fin.ext (offset i.val a.isLt b.isLt (by simpa [Nat.add_comm i.val] using h))

variable {J H W : Type} [DecidableEq J] [DecidableEq H] [DecidableEq W]
/-- Jobs are ordered (omitted center, host) pairs. Distinct jobs must
receive different unordered pairs. Jobs on one host must avoid endpoints too. -/
def Valid (host : J → H) (pool : J → Finset W) (jobs : Finset J) (p : J → Finset W) :=
  (∀ j ∈ jobs, p j ⊆ pool j ∧ (p j).card = 2) ∧
  ∀ i ∈ jobs, ∀ j ∈ jobs, i ≠ j →
    p i ≠ p j ∧ (host i = host j → Disjoint (p i) (p j))

theorem greedy {s : ℕ} (host : J → H) (pool : J → Finset W)
    (enough : ∀ i, 4*s ≤ (pool i).card) (jobs : Finset J)
    (total : jobs.card ≤ s*(s-1))
    (localBound : ∀ h, (jobs.filter fun i => host i = h).card ≤ s-1) :
    ∃ p, Valid host pool jobs p := by
  induction jobs using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp [Valid]⟩
  | @insert i jobs hi ih =>
    have sub := subset_insert i jobs
    have lb (h : H) : (jobs.filter fun j => host j = h).card ≤ s-1 :=
      le_trans (card_le_card (filter_subset_filter _ sub)) (localBound h)
    have bound := le_trans (card_le_card sub) total
    obtain ⟨p,good,pair⟩ := ih bound lb
    let own := jobs.filter fun j => host j = host i
    let used := own.biUnion p
    have size : used.card ≤ (s-1)*2 := calc
      _ ≤ ∑ j ∈ own, (p j).card := card_biUnion_le
      _ ≤ own.card • (2 : ℕ) := sum_le_card_nsmul _ _ _ (fun j hj =>
        (good j (mem_filter.mp hj).1).2.le)
      _ ≤ _ := Nat.mul_le_mul_right 2 (lb _)
    let rest := pool i \ used
    have pos : 1 ≤ s := by
      rw [card_insert_of_notMem hi] at total
      by_contra! h; rw [show s = 0 by omega] at total; simp at total
    have cnt : 2*s+2 ≤ rest.card := by
      have h : (pool i).card - used.card ≤ rest.card := le_card_sdiff _ _
      have := enough i
      omega
    have lt : (jobs.image p).card < (powersetCard 2 rest).card := by
      rw [card_powersetCard]
      apply lt_of_lt_of_le _ (Nat.choose_le_choose 2 cnt)
      apply lt_of_le_of_lt (le_trans card_image_le bound)
      rw [Nat.choose_two_right,show 2*s+2-1=2*s+1 by omega]
      have lt : 2*(s*(s-1)+1) ≤ (2*s+2)*(2*s+1) := by
        have h := Nat.mul_le_mul_left s (Nat.sub_le s 1)
        nlinarith
      omega
    obtain ⟨q,hq,new⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨qs,qn⟩ := mem_powersetCard.mp hq
    have fresh (j) (h : j ∈ jobs) : q ≠ p j ∧ (host i = host j → Disjoint q (p j)) := by
      refine ⟨fun e => new (mem_image.mpr ⟨j,h,e.symm⟩), fun he => disjoint_left.mpr ?_⟩
      exact fun u hu hv => (mem_sdiff.mp (qs hu)).2
        (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨h,he.symm⟩,hv⟩)
    refine ⟨Function.update p i q,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [Function.update_self]; exact ⟨Subset.trans qs sdiff_subset,qn⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]; exact good j h
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|mj <;> rcases mem_insert.mp hk with rfl|mk
      · exact (ne rfl).elim
      · rw [Function.update_self, Function.update_of_ne ne.symm]; exact fresh k mk
      · rw [Function.update_self, Function.update_of_ne ne]
        exact ⟨(fresh j mj).1.symm,fun e => ((fresh j mj).2 e.symm).symm⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem mj hi),
          Function.update_of_ne (ne_of_mem_of_not_mem mk hi)]
        exact pair j mj k mk ne
end OB.Packing
