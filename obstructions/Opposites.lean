import Residues

/-! Pairing opposite residues with their correct multiplicities. -/
namespace PteEleven
noncomputable section
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem pair_sum (hp : p = 2*(p/2)+1) (f : ZMod p → ℕ) :
    ∑ x, f x = f 0 + ∑ j ∈ range (p/2), (f (↑(j+1:ℕ)) + f (-↑(j+1:ℕ))) := by
  have h : ∑ x, f x = ∑ i ∈ range p, f i := by
    symm
    apply sum_bij (fun (i : ℕ) _ => (i:ZMod p))
    · exact fun _ _ => mem_univ _
    · intro a ha b hb e
      have e' := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)] at e'
    · exact fun x _ => ⟨x.val,mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val _⟩
    · exact fun _ _ => rfl
  rw [h]
  conv_lhs => arg 1; rw [hp]
  rw [sum_range_succ',Nat.cast_zero,show 2*(p/2) = p/2+p/2 by omega,sum_range_add,
    add_comm _ (f 0),sum_add_distrib]
  congr 1
  congr 1
  rw [← sum_range_reflect (fun i : ℕ => f (↑(p/2+i+1:ℕ))) (p/2)]
  apply sum_congr rfl; intro i hi
  congr 1
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Nat.cast_add,show p/2+(p/2-1-i)+1+(i+1)=p by have := mem_range.mp hi; omega,
    ZMod.natCast_self]

theorem list_range_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem neg_cast (i : ℕ) (hi : i < p/2) : ((p-1-i:ℕ) : ZMod p) = -↑(i+1:ℕ) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Nat.cast_add,show p-1-i+(i+1)=p by omega,ZMod.natCast_self]

end
end PteEleven
