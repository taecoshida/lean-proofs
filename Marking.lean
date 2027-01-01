module
public import ReverseBoard
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film

variable {P U W X H : Type} [Fintype P] [DecidableEq P] [Fintype U] [Fintype W]
  [AddCommGroup X] [AddCommGroup H] {d n : ℕ}
variable {D : Board n d P} {C : Matrix W U ℤ}
namespace Plays
variable (A : Plays D C) (e : Module.Basis U ℤ X) (v : W → X)
    (hv : ∀ w, v w = ∑ u, C w u • e u)

def wire (p : P) := act D.B (place A.input (fun j => A.a j • e j)) p

omit [Fintype W] in
theorem recover (u : U) : act D.M (A.wire e) (A.input u) = A.a u • e u := by
  unfold wire
  rw [undo D.right,here]

include hv in
omit [Fintype W] in
theorem sample (w : W) : A.wire e (A.output w) = A.b w • v w := by
  rw [wire,expand,hv,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [A.coeff,smul_smul,mul_assoc _ (A.a i),A.aa,mul_one,smul_smul]

omit [Fintype W] in
theorem lift_values (g : P → H) (hg : ∀ p, p ∉ Set.range A.input → act D.M g p = 0) :
    ∃ L : X →ₗ[ℤ] H, ∀ p, L (A.wire e p) = g p := by
  let L := e.constr ℤ fun i => A.a i • act D.M g (A.input i)
  have he (u : U) : L (A.a u • e u) = act D.M g (A.input u) := by
    rw [map_smul]
    simp only [L,Module.Basis.constr_basis,smul_smul,A.aa,one_smul]
  have ha : L ∘ place A.input (fun j => A.a j • e j) = act D.M g := by
    ext p
    by_cases hp : p ∈ Set.range A.input
    · obtain ⟨i,rfl⟩ := hp
      rw [Function.comp_apply,here,he]
    rw [Function.comp_apply,away _ _ _ hp,map_zero,hg _ hp]
  refine ⟨L,fun p => ?_⟩
  calc
    _ = act D.B (L ∘ place A.input (fun j => A.a j • e j)) p := by
      simp only [wire,act,map_sum,map_smul,Function.comp_apply]
    _ = _ := by rw [ha,undo D.left]

omit [Fintype W] in
theorem uniq (L K : X →ₗ[ℤ] H) (he : ∀ p, L (A.wire e p) = K (A.wire e p)) : L = K := by
  apply e.ext
  intro i
  have h : L (act D.M (A.wire e) (A.input i)) = K (act D.M (A.wire e) (A.input i)) := by
    simp only [act,map_sum,map_smul,he]
  rw [A.recover,map_smul,map_smul] at h
  simpa only [smul_smul,A.aa,one_smul] using congrArg (A.a i • ·) h

def rows (S : Set W) := Set.range D.r \ (D.r ∘ A.output) '' S
def cols := D.c '' (Set.range A.input)ᶜ

omit [Fintype U] [Fintype W] in
theorem live (S : Set W) (p : P) : D.r p ∈ A.rows S ↔ p ∉ A.output '' S := by
  rw [rows,Set.mem_sdiff,Set.image_comp]
  constructor
  · exact fun h he => h.2 ⟨p,he,rfl⟩
  · exact fun h => ⟨⟨p,rfl⟩,fun ⟨q,hq,he⟩ => h (D.row_inj he ▸ hq)⟩

def tag (S : Set W) (q : Finset (Fin n)) : quotient v S :=
  if h : q ∈ Set.range D.r then (subgroup v S).mkQ (A.wire e h.choose) else 0

omit [Fintype W] in
theorem val (S : Set W) (p : P) : A.tag e v S (D.r p) = (subgroup v S).mkQ (A.wire e p) := by
  have h : D.r p ∈ Set.range D.r := ⟨p,rfl⟩
  rw [tag,dite_eq_left h,D.row_inj h.choose_spec]

include hv in
omit [Fintype W] in
theorem off (S : Set W) (q : Finset (Fin n)) (hq : q ∉ A.rows S) : A.tag e v S q = 0 := by
  by_cases h : q ∈ Set.range D.r
  · obtain ⟨p,rfl⟩ := h
    rw [A.live,not_not] at hq
    obtain ⟨w,hw,rfl⟩ := hq
    rw [A.val,A.sample e v hv,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,hw,rfl⟩)
  exact dite_eq_right h

end Plays
end Film
end
#print axioms Film.Plays.lift_values
#print axioms Film.Plays.off
