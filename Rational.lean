module
public import Solution
@[expose] public section


/-! A direct chain-level proof that finiteness of the integral group
implies rational acyclicity in the corresponding degree. -/
open Finset
namespace HomotopyTypes
variable {V : Type} [LinearOrder V] [Fintype V]

def qBoundary (f : Finset V → ℚ) (G : Finset V) : ℚ :=
  ∑ v ∈ Gᶜ, (incidence v G : ℚ) * f (insert v G)

def SupportedQ (T : Set (Finset V)) (k : ℕ) (f : Finset V → ℚ) : Prop :=
  ∀ G, f G ≠ 0 → G ∈ T ∧ G.card = k

def RationalAcyclic (T : Set (Finset V)) : Prop :=
  ∀ k (f : Finset V → ℚ), SupportedQ T k f → qBoundary f = 0 →
    ∃ y, SupportedQ T (k+1) y ∧ qBoundary y = f

omit [LinearOrder V] in
theorem clear_denominators (f : Finset V → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : Finset V → ℤ, ∀ G, (g G : ℚ) = f G * n := by
  let n := ∏ G, (f G).den
  have hp : 0 < n := Finset.prod_pos (fun i _ => Rat.den_pos _)
  have hd : ∀ G, (f G).den ∣ n := fun G => Finset.dvd_prod_of_mem _ (mem_univ G)
  choose a ha using hd
  refine ⟨n,hp,fun G => (f G).num * a G,fun G => ?_⟩
  rw [ha G,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
  simp

theorem rational_acyclic {T : Set (Finset V)} (h : ∀ k, Finite (Homology T k)) :
    RationalAcyclic T := by
  intro k f hf h0
  obtain ⟨n,hn,g,hg⟩ := clear_denominators f
  have hgc : g ∈ cycles T k := by
    refine ⟨fun G hG => hf G (fun he => hG ?_),LinearMap.mem_ker.mpr ?_⟩
    · have h1 := hg G
      rw [he,zero_mul] at h1
      exact_mod_cast h1
    funext G
    have hb : (boundary g G : ℚ) = qBoundary f G * n := by
      simp only [boundary_apply, qBoundary, Int.cast_sum, Int.cast_mul,hg,sum_mul, mul_assoc]
    rw [h0,Pi.zero_apply,zero_mul] at hb
    exact_mod_cast hb
  let z : cycles T k := ⟨g,hgc⟩
  let u : Homology T k := Submodule.Quotient.mk z
  let b := addOrderOf u
  have hb : 0 < b := addOrderOf_pos u
  have hh : Submodule.Quotient.mk (p := ((chains T (k+1)).map boundary).comap
      (cycles T k).subtype) (b • z) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    exact addOrderOf_nsmul_eq_zero u
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.mem_map] at hh
  obtain ⟨w,hw,hw'⟩ := hh
  change boundary w = b • g at hw'
  refine ⟨fun F => (w F : ℚ) / ((b : ℚ)*n),fun F hnz => hw F (fun hh => hnz (by simp [hh])),?_⟩
  funext G
  have hnz : (b : ℚ)*n ≠ 0 := by positivity
  have e : qBoundary (fun F => (w F : ℚ) / ((b : ℚ)*n)) G =
      (boundary w G : ℚ) / ((b : ℚ)*n) := by
    simp only [qBoundary,boundary_apply,Int.cast_sum, Int.cast_mul,← mul_div_assoc,
      sum_div]
  rw [e,hw',Pi.smul_apply,nsmul_eq_mul,Int.cast_mul, Int.cast_natCast,hg,div_eq_iff hnz]
  ring

end HomotopyTypes
#print axioms HomotopyTypes.rational_acyclic
