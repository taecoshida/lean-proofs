module
public import Lattice
public import Solution
@[expose] public section


/-! Integral torsion in degree d-1, with no full-skeleton or
rational acyclicity assumption on the complex. -/
open Finset
namespace HomotopyTypes
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V]

def rows (V : Type) [LinearOrder V] [Fintype V] [OrderBot V] (d : ℕ) :=
  (univ.erase (⊥ : V)).powersetCard d

variable {d : ℕ} {T : Set (Finset V)}
theorem row_iff {G : Finset V} : G ∈ rows V d ↔ ⊥ ∉ G ∧ G.card = d := by
  rw [rows, mem_powersetCard]
  constructor
  · exact fun ⟨h,hc⟩ => ⟨fun hm => (mem_erase.mp (h hm)).1 rfl,hc⟩
  · exact fun ⟨h,hc⟩ => ⟨fun i hi => mem_erase.mpr ⟨by rintro rfl; exact h hi,mem_univ _⟩,hc⟩

def proj (d : ℕ) : (Finset V → ℤ) →ₗ[ℤ] (↥(rows V d) → ℤ) where
  toFun f q := f q.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def columns (T : Set (Finset V)) (d : ℕ) :=
  {x | ∃ F ∈ T, F.card = d+1 ∧ x = proj d (boundary (cell F))}

theorem column_norm {v : ↥(rows V d) → ℤ} (hv : v ∈ columns T d) :
    ∑ i, ((v i : ℝ)^2) ≤ (d:ℝ)+1 := by
  obtain ⟨F,_,hc,rfl⟩ := hv
  have he : ∀ q : ↥(rows V d), ((boundary (cell F) q.val : ℝ)^2) =
      ∑ t ∈ F, if F.erase t = q.val then (1:ℝ) else 0 := by
    intro q
    rw [boundary_cell_apply]
    by_cases h : ∃ t ∈ F, F.erase t = q.val
    · obtain ⟨t,ht,e⟩ := h
      have hn : ∀ u ∈ F, u ≠ t → F.erase u ≠ q.val :=
        fun u hu hne e' => hne ((erase_inj F hu).mp (e'.trans e.symm))
      rw [sum_eq_single_of_mem t ht (fun u hu hne => ite_eq_right (hn u hu hne)),
        sum_eq_single_of_mem t ht (fun u hu hne => ite_eq_right (hn u hu hne)),
        ite_eq_left e,ite_eq_left e]
      rw [← Int.cast_pow,pow_two,incidence_sq,Int.cast_one]
    · push Not at h
      rw [sum_eq_zero (fun t ht => ite_eq_right (h t ht)),
          sum_eq_zero (fun t ht => ite_eq_right (h t ht))]
      norm_num
  change (∑ q : ↥(rows V d), ((boundary (cell F) q.val : ℝ)^2)) ≤ _
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ F, (1:ℝ) := by
      refine sum_le_sum (fun t _ => ?_)
      by_cases h : F.erase t ∈ rows V d
      · rw [sum_eq_single (⟨F.erase t,h⟩ : ↥(rows V d))]
        · simp
        · intro q _ hq
          exact ite_eq_right (fun e => hq (Subtype.ext e.symm))
        · simp
      · rw [sum_eq_zero (fun q _ => ite_eq_right (show F.erase t ≠ q.val from
            fun e => h (e.symm ▸ q.property)))]
        norm_num
    _ = _ := by simp [hc]

theorem projected_span {u : Finset V → ℤ} (hu : u ∈ chains T (d+1)) :
    proj d (boundary u) ∈ Submodule.span ℤ (columns T d) := by
  rw [eq_sum_cell u,map_sum,map_sum]
  apply Submodule.sum_mem
  intro F _
  rw [map_smul,map_smul]
  by_cases h : u F = 0
  · rw [h,zero_smul]; exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F,(hu F h).1,(hu F h).2,rfl⟩)

theorem projected_lift {z : ↥(rows V d) → ℤ} (hz : z ∈ Submodule.span ℤ (columns T d)) :
    ∃ u ∈ chains T (d+1), proj d (boundary u) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F,hF,hc,rfl⟩ := hx
    refine ⟨cell F,?_,rfl⟩
    intro G hG
    have h : G = F := by by_contra h; exact hG (by simp [cell,h])
    exact h.symm ▸ And.intro hF hc
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u,h1,rfl⟩ := hu
    obtain ⟨v,h2,rfl⟩ := hv
    exact ⟨u+v,Submodule.add_mem _ h1 h2,by simp⟩
  | smul a _ _ hu =>
    obtain ⟨u,h1,rfl⟩ := hu
    exact ⟨a • u,Submodule.smul_mem _ _ h1,by rw [map_smul, map_smul]⟩

theorem projected_zero (z : cycles T d) :
    (Submodule.Quotient.mk z : Homology T d) = 0 ↔
      proj d z.val ∈ Submodule.span ℤ (columns T d) := by
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.mem_map]
  constructor
  · rintro ⟨u,hu,e⟩
    change boundary u = z.val at e
    rw [← e]; exact projected_span hu
  · intro h
    obtain ⟨u,hu,he⟩ := projected_lift h
    refine ⟨u,hu,?_⟩
    change boundary u = z.val
    have hz : boundary z.val = 0 := z.property.2
    rw [cycle_eq (boundary_boundary u), cycle_eq hz]
    refine sum_congr rfl (fun q hq => ?_)
    by_cases hc : q.card = d
    · have eq := congrFun he ⟨q,row_iff.mpr ⟨(mem_filter.mp hq).2,hc⟩⟩
      change boundary u q = z.val q at eq
      rw [eq]
    have e1 : z.val q = 0 := by by_contra h0; exact hc (z.property.1 q h0).2
    have e2 : boundary u q = 0 := by
      rw [boundary_apply]
      refine sum_eq_zero (fun v hv => ?_)
      have h0 : u (insert v q) = 0 := by
        by_contra hne
        have := (hu _ hne).2
        rw [card_insert_of_notMem (mem_compl.mp hv)] at this
        omega
      rw [h0,mul_zero]
    rw [e1,e2]

abbrev Torsion (T : Set (Finset V)) (d : ℕ) := ↥(Submodule.torsion ℤ (Homology T d))

theorem torsion_square (T : Set (Finset V)) (d : ℕ) :
    Finite (Torsion T d) ∧ (Nat.card (Torsion T d) : ℝ)^2 ≤
      ((d:ℝ)+1) ^ ((Fintype.card V - 1).choose d) := by
  classical
  choose f hf using fun x : Torsion T d => Submodule.Quotient.mk_surjective _ x.val
  have hc : Fintype.card ↥(rows V d) = (Fintype.card V - 1).choose d := by
    rw [Fintype.card_coe,rows,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
  rw [← hc]
  refine TorsionBound.torsion_representatives (columns T d) _ (by simp)
    (fun _ h => column_norm h) (fun x => proj d (f x).val) ?_ ?_
  · intro x y
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp (x-y).property
    refine ⟨a.val,nonZeroDivisors.ne_zero a.property,?_⟩
    have hz : (Submodule.Quotient.mk (a.val • (f x - f y)) : Homology T d) = 0 := by
      rw [Submodule.Quotient.mk_smul,Submodule.Quotient.mk_sub,hf,hf]
      exact ha
    simpa only [Submodule.coe_smul_of_tower,Submodule.coe_sub,map_smul,map_sub]
      using (projected_zero _).mp hz
  · intro x y h
    have hz := (projected_zero (f x - f y)).mpr (by simpa using h)
    rw [Submodule.Quotient.mk_sub,hf,hf,sub_eq_zero] at hz
    exact Subtype.ext hz

theorem torsion_upper (T : Set (Finset V)) (d : ℕ) :
    (Nat.card (Torsion T d) : ℝ) ≤ ((d:ℝ)+1) ^ (((Fintype.card V - 1).choose d : ℝ) / 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_natCast (((d:ℝ)+1) ^ (((Fintype.card V - 1).choose d : ℝ) / 2)), ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),Real.rpow_natCast]
  exact (torsion_square T d).2
end
end HomotopyTypes
#print axioms HomotopyTypes.torsion_square
#print axioms HomotopyTypes.torsion_upper
