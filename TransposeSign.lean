module
public import Solution
@[expose] public section

/-! The signed transpose rule for complementary face families.
Both sides use the actual signed boundary operator. -/
open Finset HomotopyTypes
namespace Complementary
noncomputable section
variable {V : Type} [LinearOrder V] {U F Q : Finset V}

def sign (U F : Finset V) := ∏ i ∈ F, incidence i U

theorem squared (U F : Finset V) : sign U F * sign U F = 1 := by
  rw [sign,← prod_mul_distrib]
  exact prod_eq_one (fun i _ => incidence_sq i U)

theorem signs (hF : F ⊆ U) (x : V) (hx : x ∈ F) :
    incidence x (U \ F) =
    sign U F * sign U (F.erase x) * incidence x (F.erase x) := by
  have h : sign U F * sign U (F.erase x) = incidence x U := by
    have hh : sign U F = incidence x U * sign U (F.erase x) :=
      (mul_prod_erase _ _ hx).symm
    rw [hh,mul_assoc,squared,mul_one]
  have he : (U.filter (· < x)).card =
      ((U \ F).filter (· < x)).card + ((F.erase x).filter (· < x)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext y
      simp only [mem_filter,mem_union,mem_sdiff,mem_erase]
      by_cases hy : y ∈ F
      · have := hF hy
        simp only [this,hy]
        grind
      · simp [hy]
    · rw [disjoint_left]
      intro y hy hy'
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_erase.mp (mem_filter.mp hy').1).2
  have hf : incidence x U = incidence x (U \ F) * incidence x (F.erase x) := by
    unfold incidence; rw [he,pow_add]
  rw [h,hf,mul_assoc,incidence_sq,mul_one]

theorem complements (hQ : Q ⊆ U) (hF : F ⊆ U) (x : V) :
    x ∈ U \ Q ∧ (U \ Q).erase x = U \ F ↔ x ∈ F ∧ F.erase x = Q := by
  constructor
  · rintro ⟨hx,he⟩
    have hm : x ∈ F := by
      by_contra hn
      have : x ∈ U \ F := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hn⟩
      rw [← he] at this
      exact notMem_erase _ _ this
    refine ⟨hm,?_⟩
    ext y
    have hh := Finset.ext_iff.mp he y
    simp only [mem_sdiff,mem_erase] at hh hx ⊢
    grind
  · rintro ⟨hx,rfl⟩
    refine ⟨mem_sdiff.mpr ⟨hF hx,notMem_erase _ _⟩,?_⟩
    ext y
    simp only [mem_sdiff,mem_erase]
    grind

variable [Fintype V]
theorem extend (hF : F ⊆ U) (Q : Finset V) :
    boundary (cell F) Q = ∑ x ∈ U, if x ∈ F ∧ F.erase x = Q then incidence x Q else 0 := by
  rw [boundary_cell_apply]
  refine Eq.trans ?_ (sum_subset hF (fun x _ hn => by simp [hn]))
  exact sum_congr rfl (fun x hx => by simp [hx])

theorem transpose (hQ : Q ⊆ U) (hF : F ⊆ U) :
    boundary (cell (U \ Q)) (U \ F) =
      sign U F * sign U Q * boundary (cell F) Q := by
  rw [extend (sdiff_subset (s:=U) (t:=Q)),extend hF,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [complements hQ hF]
  split
  · next h =>
      rw [← h.2]
      exact signs hF x h.1
  · rw [mul_zero]
end
end Complementary
#print axioms Complementary.squared
#print axioms Complementary.transpose
