module
public import PackedDensity
public import NoLimit
@[expose] public section

open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]


variable {T : Set (Finset (Fin (m+1)))}

abbrev H (T : Set (Finset (Fin (m+1)))) (d : ℕ) :=
  (R m d → ℤ) ⧸ Submodule.span ℤ (columns T d)
abbrev tors (B : Type) [AddCommGroup B] := ↥(Submodule.torsion ℤ B)

def projection (T : Set (Finset (Fin (m+1)))) (d : ℕ) : Homology T d →ₗ[ℤ] H T d :=
  Submodule.liftQ _ ((Submodule.span ℤ (columns T d)).mkQ.comp
    ((proj d).comp (cycles T d).subtype)) (by
      intro z hz
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((projected_zero z).mp
        ((Submodule.Quotient.mk_eq_zero _).mpr hz)))

theorem injects (T : Set (Finset (Fin (m+1)))) (d : ℕ) :
    Function.Injective (projection T d) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  intro h
  exact (projected_zero z).mpr ((Submodule.Quotient.mk_eq_zero _).mp h)

theorem expand (y : R m d → ℤ) :
    ∃ z ∈ cycles (Set.univ : Set (Finset (Fin (m+1)))) d, proj d z = y := by
  let c : R m d → C m d := rootCol
  let z := ∑ i : R m d, y i • boundary (cell (rootCol i).val)
  have hz : z ∈ cycles (faces c) d :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (lift_row c i))
  refine ⟨z,⟨fun G hG => ⟨Set.mem_univ _,(hz.1 G hG).2⟩,hz.2⟩,?_⟩
  unfold z
  rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  simp_rw [map_smul,Pi.smul_apply,smul_eq_mul]
  change (∑ i, y i * A _ d j (rootCol i)) = _
  simp [root_column]

theorem full_eq (h : ∀ F, F.card ≤ d → F ∈ T) :
    Nonempty (Homology T d ≃ₗ[ℤ] H T d) := by
  refine ⟨LinearEquiv.ofBijective (projection T d) ⟨injects _ _,?_⟩⟩
  intro x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z,hz,he⟩ := expand y
  have hc : z ∈ cycles T d := ⟨fun F hF => ⟨h F (hz.1 F hF).2.le,(hz.1 F hF).2⟩,hz.2⟩
  subst y
  exact ⟨Submodule.Quotient.mk (⟨z,hc⟩ : cycles T d),rfl⟩

theorem tor_eq (h : IsComplex T) (d : ℕ) :
    Nonempty (Torsion T d ≃ₗ[ℤ] tors (H T d)) := by
  have hi := injects T d
  refine ⟨LinearEquiv.ofBijective (torMap (projection T d))
    ⟨fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)),?_⟩⟩
  intro x
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ x.val
  obtain ⟨z,hz,he⟩ := expand y
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp x.property
  have ht : (Submodule.Quotient.mk (a.val • y) : H T d) = 0 := by
    rw [Submodule.Quotient.mk_smul,hy]; exact ha
  let u : cycles (Set.univ : Set (Finset (Fin (m+1)))) d := ⟨z,hz⟩
  have hz' : a.val • z ∈ chains T d := by
    have hm := (Submodule.Quotient.mk_eq_zero _).mp ht
    rw [← he,← map_smul] at hm
    let v : cycles (Set.univ : Set (Finset (Fin (m+1)))) d := a.val • u
    have hspan : proj d v.val ∈ Submodule.span ℤ (columns T d) := hm
    obtain ⟨f,hf,ef⟩ := projected_lift hspan
    have b : boundary f = v.val := by
      rw [cycle_eq (boundary_boundary f),cycle_eq (show boundary v.val = 0 from v.property.2)]
      refine sum_congr rfl (fun F hF => ?_)
      by_cases hh : F.card = d
      · have e := congrFun ef ⟨F,row_iff.mpr ⟨(mem_filter.mp hF).2,hh⟩⟩
        change boundary f F = v.val F at e
        rw [e]
      have h1 : v.val F = 0 := by by_contra hn; exact hh (v.property.1 F hn).2
      have h2 : boundary f F = 0 := by
        by_contra hn
        exact hh (((topBoundary h d ⟨f,hf⟩).property F hn).2)
      rw [h1,h2]
    change v.val ∈ chains T d
    rw [← b]
    exact (topBoundary h d ⟨f,hf⟩).property
  have hc : z ∈ cycles T d := ⟨fun F hF => hz' F (mul_ne_zero
    (nonZeroDivisors.ne_zero a.property) hF),hz.2⟩
  let l : Homology T d := Submodule.Quotient.mk (⟨z,hc⟩ : cycles T d)
  have hl : projection T d l = x.val := by
    change (Submodule.Quotient.mk (proj d z) : H T d) = _
    rw [he,hy]
  have hl' : l ∈ Submodule.torsion ℤ (Homology T d) := by
    refine (Submodule.mem_torsion_iff _).mpr ⟨a,?_⟩
    apply hi
    change projection T d (a.val • l) = _
    rw [map_smul,hl,map_zero]; exact ha
  exact ⟨⟨l,hl'⟩,Subtype.ext hl⟩

#print axioms full_eq
#print axioms tor_eq
end
end PowerPack
