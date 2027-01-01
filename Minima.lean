module
public import Groups
public import Room
public import Torsion
@[expose] public section


/-! The two minimization problems on labelled vertex sets.
The tree class only imposes the conditions in the definition of T^Q.
The stronger face count and the other integral vanishing are not assumed. -/
namespace VertexCost
noncomputable section
open Real HomotopyTypes HomotopyTypes.Blocks

def onVertices {n : ℕ} (d : ℕ) (T : Set (Finset (Fin n))) :=
  IsComplex T ∧ (∀ v, {v} ∈ T) ∧ (∀ F ∈ T, F.card ≤ d+1) ∧ (∃ F ∈ T, F.card = d+1)

def admits (d : ℕ) (G : Type) [AddCommGroup G] (n : ℕ) :=
  ∃ T : Set (Finset (Fin n)), onVertices d T ∧ Nonempty (Torsion T d ≃+ G)

def treeAt (d : ℕ) (G : Type) [AddCommGroup G] (n : ℕ) :=
  ∃ T : Set (Finset (Fin n)), onVertices d T ∧ (∀ F, F.card ≤ d → F ∈ T) ∧
    RationalAcyclic T ∧ Nonempty (Homology T d ≃+ G)

def ordinary (d : ℕ) (G : Type) [AddCommGroup G] := sInf {n | admits d G n}
def tree (d : ℕ) (G : Type) [AddCommGroup G] := sInf {n | treeAt d G n}
def x (d : ℕ) (G : Type) := (logSize G) ^ ((d:ℝ)⁻¹)
def alpha (d : ℕ) (G : Type) := invPhi (x d G)

variable {n d : ℕ} (G : Type) [Finite G]

theorem tree_admits [AddCommGroup G] (h : treeAt d G n) : admits d G n := by
  obtain ⟨T,hT,_,_,⟨e⟩⟩ := h
  have : Finite (Homology T d) := Finite.of_injective e e.injective
  let f : Torsion T d →+ Homology T d := (Submodule.torsion ℤ (Homology T d)).subtype.toAddMonoidHom
  refine ⟨T,hT,⟨(AddEquiv.ofBijective f ⟨fun _ _ h => Subtype.ext h,?_⟩).trans e⟩⟩
  intro z
  refine ⟨⟨z,(Submodule.mem_torsion_iff _).mpr ?_⟩,rfl⟩
  refine ⟨⟨(addOrderOf z : ℤ),mem_nonZeroDivisors_of_ne_zero (by
    exact_mod_cast (addOrderOf_pos z).ne')⟩,?_⟩
  change (addOrderOf z : ℤ) • z = 0
  rw [natCast_zsmul,addOrderOf_nsmul_eq_zero]

variable [Nontrivial G]

theorem size_ge : 1 ≤ logSize G := by
  let := Fintype.ofFinite G
  have h : 2 ≤ Nat.card G := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  unfold logSize
  exact (one_le_div (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    (log_le_log (by norm_num) (by exact_mod_cast h))

theorem x_ge (d : ℕ) : 1 ≤ x d G := one_le_rpow (size_ge G) (by positivity)

theorem alpha_ge (d : ℕ) : 1 ≤ alpha d G := (inverse (x_ge G d)).1

theorem alpha_spec (d : ℕ) : phi (alpha d G) = x d G := (inverse (x_ge G d)).2

theorem alpha_pow (hd : 2 ≤ d) : phi (alpha d G)^d = logSize G := by
  rw [alpha_spec,x,rpow_inv_natCast_pow ((by norm_num : (0:ℝ)≤1).trans (size_ge G)) (by omega)]

variable [AddCommGroup G]

theorem vertex_upper (hd : 2 ≤ d) :
    ∃ n, treeAt d G n ∧ (n:ℝ) ≤ alpha d G*d + 420*alpha d G*√d := by
  obtain ⟨m,p,hm,hp,h13,hcap,hu⟩ := capacity hd (alpha_ge G d)
  rw [alpha_pow G hd] at hcap
  obtain ⟨T,hT⟩ := of_digits (n:=m+1+12*p+1) (d:=d)
    (fun _ z hz hc => blocks_v3 (s:=m+1) hp h13 (by omega) z hz (by
      simpa only [Nat.add_sub_cancel,show m+1-2=m-1 by omega,room] using hc)) G hcap
  obtain ⟨a,b,c,f,g,_,r,e,_⟩ := hT
  exact ⟨_,⟨T,⟨a,b,f,g⟩,c,r,e⟩,hu⟩

theorem minima (hd : 2 ≤ d) :
    admits d G (ordinary d G) ∧ treeAt d G (tree d G) ∧ ordinary d G ≤ tree d G ∧
    (tree d G:ℝ) ≤ alpha d G*d + 420*alpha d G*√d := by
  obtain ⟨n,h,hu⟩ := vertex_upper G hd
  have ht : treeAt d G (tree d G) := Nat.sInf_mem (s:={m | treeAt d G m}) ⟨n,h⟩
  have ht' : tree d G ≤ n := Nat.sInf_le (s:={m | treeAt d G m}) h
  exact ⟨Nat.sInf_mem (s:={m | admits d G m}) ⟨n,tree_admits G h⟩,ht,
    Nat.sInf_le (s:={m | admits d G m}) (tree_admits G ht),(Nat.cast_le.mpr ht').trans hu⟩

theorem vertex_lower_aux (h : admits d G n) :
    d+1 ≤ n ∧ logSize G ≤ (d:ℝ)*(n.choose d:ℝ) := by
  obtain ⟨T,⟨_,_,_,F,_,he⟩,⟨e⟩⟩ := h
  have hn : d+1 ≤ n := by simpa only [he,Fintype.card_fin] using F.card_le_univ
  have : NeZero n := ⟨by omega⟩
  have hT := (torsion_square T d).2
  rw [Nat.card_congr e.toEquiv,Fintype.card_fin] at hT
  have h1 : (0:ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos (α:=G))
  have h2 := log_le_log (by positivity) hT
  rw [log_pow,log_pow,Nat.cast_ofNat] at h2
  have h3 : ((n-1).choose d:ℝ) ≤ n.choose d := by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le n 1)
  have h4 : log ((d:ℝ)+1) ≤ d := by
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ)<d+1)]
  have h5 : 1 ≤ 2*log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨hn,(div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr ?_⟩
  linarith only [h2, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) ((n-1).choose d)),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ (d:ℝ)*n.choose d by positivity)]

end
end VertexCost
#print axioms VertexCost.minima
#print axioms VertexCost.vertex_lower_aux
