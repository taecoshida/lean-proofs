import IntegralRepresentative
import LatticeBridge
import TreeComparison
open Matrix
open scoped Classical
namespace KSProbe.BT
noncomputable section


theorem scalar_image (M : FM) (a : F) (S : Set Plane) :
    (a • M).mulVec '' S = dilation a (M.mulVec '' S) := by
  rw [dilation,Set.image_image]
  simp only [smul_mulVec]

theorem moves_scale (M : FM) (a : F) (S : Set Plane) :
    M.mulVec '' dilation a S = dilation a (M.mulVec '' S) := by
  simp only [dilation,Set.image_image,mulVec_smul]

theorem forget_scale {a : F} (ha : a ≠ 0) (S T : Set Plane) :
    (∃ c : F, c ≠ 0 ∧ dilation c (dilation a S) = T) ↔
      ∃ c : F, c ≠ 0 ∧ dilation c S = T := by
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨c*a,mul_ne_zero hc ha,by rwa [compose_scale] at he⟩
  rintro ⟨c,hc,he⟩
  exact ⟨c/a,div_ne_zero hc ha,by rw [compose_scale,div_mul_cancel₀ _ ha,he]⟩

theorem acts_on_lattices (g : Gam) {G : G2} (hG : rho g = pg G)
    {x y : Vertex} {L N : Submodule R Plane} (hx : represents x L) (hy : represents y N) :
    act g x = y ↔ ∃ c : F, c ≠ 0 ∧ dilation c (G.val.mulVec '' (L : Set Plane)) = N := by
  obtain ⟨A,ha,he⟩ := pgl_clear g
  obtain ⟨a,ha',he'⟩ := pg_equal.mp (he.symm.trans hG)
  change G.val = a • inc.mapMatrix A at he'
  obtain ⟨_,B,hb,t,rfl,ht,hb'⟩ := hx
  have hh : (A*B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero ha.1 hb
  rw [act_mk ha,same_class (standard (ha:=hh)) hy,field_action,hb',moves_scale,
    forget_scale (inc_ne ht),he',scalar_image,forget_scale ha']

theorem quaternion_comparison :
    ∃ (ρ : SO3 →* PG) (e : cosetGraph ≃g subdivision),
      (∀ (g : SO3) (q : HQ) (h : lifts g q), ρ g = pg (groupMatrix q h.1)) ∧
      (∀ (g : Gam) v, e (g • v) = move g (e v)) ∧
      (∀ a : Old, e (.inl a) = .inl (phi a)) ∧
      (∀ m : Mid, e (.inr m) = .inr (psi m)) ∧
      ∀ (g : Gam) (G : G2), ρ g = pg G → ∀ (x y : Vertex) (L N : Submodule R Plane),
        represents x L → represents y N →
        (act g x = y ↔ ∃ c : F, c ≠ 0 ∧ dilation c (G.val.mulVec '' (L : Set Plane)) = N) :=
  ⟨rho,comparison,fun _ _ h => pg_lift h,equivariant,on_old,on_mid,
    fun g _ h _ _ _ _ hx hy => acts_on_lattices g h hx hy⟩

#print axioms acts_on_lattices
#print axioms quaternion_comparison
end
end KSProbe.BT
