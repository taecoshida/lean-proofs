module
public import Cut
@[expose] public section

noncomputable section
namespace OB.Star
open Finset
variable {V : Type} [Fintype V] [LinearOrder V] (o : V)
abbrev Chord (o : V) := {p : V × V // p.1 < p.2 ∧ p.1 ≠ o ∧ p.2 ≠ o}
abbrev Z (V : Type) [Fintype V] := cycles (univ : Finset V)
def project : Z V →ₗ[ℤ] (Chord o → ℤ) where
  toFun f p := f.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inj : Function.Injective (project o) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨a,b,_⟩ := f.property
  have h0 (u v : V) (hu : u ≠ o) (hv : v ≠ o) : f.val u v = 0 := by
    rcases lt_trichotomy u v with h|rfl|h
    · exact congrFun hf ⟨(u,v),h,hu,hv⟩
    · have := a u u; omega
    · rw [a,show f.val v u = 0 from congrFun hf ⟨(v,u),h,hv,hu⟩,neg_zero]
  have h1 (u : V) (hu : u ≠ o) : f.val u o = 0 := by
    have eq := b u
    rw [sum_eq_single_of_mem o (mem_univ o) (fun j _ hj => h0 u j hu hj)] at eq
    exact eq
  apply Subtype.ext
  funext u v
  change f.val u v = 0
  by_cases hu : u = o
  · subst u
    by_cases hv : v = o
    · subst v; have := a o o; omega
    · rw [a,h1 v hv,neg_zero]
  by_cases hv : v = o
  · subst v; exact h1 u hu
  exact h0 u v hu hv

def liftOne (e : Chord o) : Z V :=
  ⟨edge o e.val.1 + edge e.val.1 e.val.2 + edge e.val.2 o, by
    refine ⟨fun i j => ?_,fun i => ?_,by simp⟩
    · simp only [Pi.add_apply]
      rw [edge_flip o _ i j, edge_flip e.val.1 _ i j, edge_flip e.val.2 _ i j]; abel
    · simp only [Pi.add_apply, sum_add_distrib,edge_sum]; omega⟩

theorem single (e p : Chord o) : project o (liftOne o e) p = if p = e then 1 else 0 := by
  obtain ⟨⟨u,v⟩,h,hu,hv⟩ := e
  obtain ⟨⟨i,j⟩,g,hi,hj⟩ := p
  have ha : ¬(i = v ∧ j = u) := by rintro ⟨rfl,rfl⟩; exact (lt_asymm g h)
  simp [project,liftOne,edge,hi,hj,ha]

def coordinates : Z V ≃ₗ[ℤ] (Chord o → ℤ) :=
  LinearEquiv.ofBijective (project o) ⟨inj o,by
    intro x
    refine ⟨∑ e, x e • liftOne o e,?_⟩
    funext p
    simp [map_sum,single]⟩
end OB.Star
