module
public import Packing
@[expose] public section

noncomputable section
namespace OB.Packing
open Finset
abbrev Vec (h : ℕ) := Fin h → ZMod 2
abbrev Points (h : ℕ) := Vec h × ZMod 2
variable {h s : ℕ}
def dot (a x : Vec h) := ∑ i, a i * x i
def omitSet (a : Vec h) : Finset (Points h) :=
  univ.filter (fun p => dot a p.1 = p.2)
theorem shifted (a x : Vec h) (i : Fin h) :
    dot a (x + Pi.single i 1) = dot a x + a i := by
  simp [dot,Pi.single_apply,mul_add,sum_add_distrib]

theorem many {a b : Vec h} (hne : a ≠ b) :
    2^h ≤ (omitSet a \ omitSet b).card * 2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! e; exact hne (funext e)
  let w : Vec h := Pi.single i 1
  let pool := omitSet a \ omitSet b
  have ok (v : Vec h) (hv : dot a v ≠ dot b v) : (v,dot a v) ∈ pool := by
    simp [pool,omitSet,Ne.symm hv]
  have alt (v : Vec h) (hv : dot a v = dot b v) : dot a (v+w) ≠ dot b (v+w) := by
    simp [w,shifted,hv,hi]
  let f : Vec h → pool × Bool := fun v =>
    if e : dot a v = dot b v then (⟨_,ok _ (alt v e)⟩,true) else (⟨_,ok v e⟩,false)
  let g : pool × Bool → Vec h := fun p => if p.2 then p.1.val.1 - w else p.1.val.1
  have H : Function.LeftInverse g f := by
    intro v; by_cases e : dot a v = dot b v <;> simp [f,g,e]
  have N := Fintype.card_le_of_injective f H.injective
  rw [Fintype.card_prod,Fintype.card_coe] at N
  simpa [Vec,ZMod.card] using N

abbrev Jobs (s : ℕ) := (univ : Finset (Fin s)).offDiag
theorem schedule (h s : ℕ) (size : 16*s ≤ 2^(h+1)) :
    ∃ (masks : Fin s ↪ Vec h) (p : Fin s × Fin s → Finset (Points h)),
    Fintype.card (Points h) = 2^(h+1) ∧
    Valid Prod.snd (fun t => omitSet (masks t.1) \ omitSet (masks t.2)) (Jobs s) p := by
  classical
  rw [pow_succ] at size
  obtain ⟨masks⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card (Vec h) by
      simp [Vec,ZMod.card]; omega)
  let pool (t : Fin s × Fin s) := if t.1 = t.2 then (univ : Finset (Points h))
    else omitSet (masks t.1) \ omitSet (masks t.2)
  have card : Fintype.card (Points h) = 2^(h+1) := by
    simp [Points,Vec,ZMod.card,pow_succ]
  have cap (t) : 4*s ≤ (pool t).card := by
    dsimp [pool]
    split
    · rw [card_univ,card,pow_succ]; omega
    · rename_i ne
      have := many (masks.injective.ne ne)
      omega
  have total : (Jobs s).card ≤ s*(s-1) := by
    simp [Jobs,offDiag_card,Nat.mul_sub]
  have loc (j : Fin s) : ((Jobs s).filter fun t => t.2 = j).card ≤ s-1 := by
    have q : ((univ : Finset (Fin s)).erase j).card = s-1 := by
      rw [card_erase_of_mem (mem_univ _)]; simp
    rw [← q]
    apply card_le_card_of_injOn Prod.fst
    · intro t ht
      obtain ⟨m,e⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨by rw [← e]; exact (mem_offDiag.mp m).2.2,mem_univ _⟩
    · intro t ht u hu e
      exact Prod.ext e ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
  obtain ⟨p,good,pair⟩ := greedy Prod.snd pool cap (Jobs s) total loc
  refine ⟨masks,p,card,?_,pair⟩
  intro t ht
  simpa [pool,(mem_offDiag.mp ht).2.2] using good t ht
end OB.Packing
