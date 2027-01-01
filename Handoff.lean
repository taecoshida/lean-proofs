module
public import Tape
@[expose] public section

open Finset HomotopyTypes Triangular Matrix
open scoped Classical
noncomputable section
namespace Film
open HomotopyTypes.Blocks Registers
variable {R H : Type} {s k N w p n : ℕ} {e : Color ↪ Fin w}

namespace Tape
variable [NeZero n] (D : Tape R n s k N w p e)

def incoming [AddCommGroup H] (g : Finset (Fin n) → H) (t : Fin N) (r : R) :=
  D.read g t (reg r) (hue (D.gate t).i)
def outgoing [AddCommGroup H] (g : Finset (Fin n) → H) (t : Fin N) (r : R) :=
  D.read g t (reg r) (hue (D.gate t).j)

theorem move_ok (t : Fin N) (r : R) (j : Fin N) (U : Finset (Fin s))
    (h5 : ∀ w ∈ U, ∀ v < N, U.erase w = D.L.S v → ∀ x y, x ≠ y →
        D.L.b v x = D.L.b t x → D.L.b v y = D.L.b t y →
        D.L.c v = D.L.c (t.val + 1) ∨ D.L.c (v+1) = D.L.c (t.val+1) →
          v = t.val ∨ v = t.val+1)
    (hj : j.val = t.val+1)
    (x y : Fin s) (hx : x ∈ U) (hy : y ∈ U)
    (ex : U.erase x = D.S t) (ey : U.erase y = D.S j)
    (u : Fin s) (hu : u ∈ U) (a : u ≠ x) (b : u ≠ y) :
    D.F.face (U.erase u) {D.b t (reg r),D.b t (hue (D.gate t).j)} ∉ Set.range D.row := by
  rintro ⟨⟨v,p⟩,e⟩
  obtain ⟨h₁,h₂⟩ := D.F.face_inj e.symm
  have hne : reg r ≠ hue (D.gate t).j := by simp [reg,src,hue]
  have hl : (D.gate v).live (reg r) (hue (D.gate t).j) ∧
      D.b v (reg r) = D.b t (reg r) ∧ D.b v (hue (D.gate t).j) = D.b t (hue (D.gate t).j) := by
    rcases Blocks.Setup.pair_cases (D.separate hne) h₂.symm with ⟨l,m⟩|⟨l,m⟩
    · exact ⟨⟨p,Or.inl (Prod.ext (D.read_col l) (D.read_col m))⟩,D.read_col l ▸ l,D.read_col m ▸ m⟩
    exact ⟨⟨p,Or.inr (Prod.ext (D.read_col l) (D.read_col m))⟩,D.read_col m ▸ m,D.read_col l ▸ l⟩
  have H := h5 u hu v v.isLt h₁ _ _ (D.idx.injective.ne hne) hl.2.1 hl.2.2
    ((D.gate v).incident hl.1)
  have er (z) (hz : z ∈ U) (hn : u ≠ z) : U.erase u ≠ U.erase z := by
    intro eq
    have h : z ∈ U.erase u := mem_erase.mpr ⟨Ne.symm hn,hz⟩
    rw [eq] at h
    exact notMem_erase _ _ h
  rcases H with h|h
  · exact er x hx a (h₁.trans ((congrArg D.L.S h).trans ex.symm))
  exact er y hy b (h₁.trans ((congrArg D.L.S (h.trans hj.symm)).trans ey.symm))

theorem transport (t j : Fin N) (hj : j.val = t.val+1) :
    ∃ z : ℤ, z*z = 1 ∧ ∀ r : R, ∃ F : Finset (Fin n), F.card = k+2+1 ∧ ⊥ ∉ F ∧
      ∀ (H : Type) [AddCommGroup H] (g : Finset (Fin n) → H),
      (∀ q, q ∉ Set.range D.row → g q = 0) →
      facetSum g F = 0 → D.incoming g j r = z • D.outgoing g t r := by
  have hu : t.val+1 < N := by omega
  have ce : (D.gate j).i = (D.gate t).j := congrArg D.L.c hj
  let c := hue (R:=R) (D.gate t).j
  have rc (r : R) : reg r ≠ c := by simp [c,reg,src,hue]
  rcases D.L.step _ hu with ⟨hb,U,x,y,hx,hy,ex,ey,hS,h5⟩|⟨hS,hb,hne⟩
  · have hb' (a) : D.b j a = D.b t a := by unfold b; rw [hj,hb]
    have hxy : x ≠ y := by rintro rfl; exact hS (ex.symm.trans ey)
    have s1 := Blocks.incidence_sq x (U.erase x)
    have s2 := Blocks.incidence_sq y (U.erase y)
    have hUc : U.card = k+1 := by
      have := card_erase_add_one hx
      rw [ex,D.L.card_eq _ t.isLt] at this
      exact this.symm
    refine ⟨-(incidence x (U.erase x) * incidence y (U.erase y)),?_,?_⟩
    · linear_combination (incidence y (U.erase y)) ^ 2 * s1 + s2
    intro r
    have hxd := D.separate (a:=t) (t:=t) (rc r)
    refine ⟨D.F.face U {D.b t (reg r),D.b t c},?_,D.F.bot_notMem _ _,?_⟩
    · rw [D.F.face_card,hUc,card_pair hxd]
    intro H _ g hg hf
    have h' : U.erase y = D.S j := by unfold S; rw [hj,ey]
    rw [D.F.facetSum_edge g (card_pair hxd) (fun m a h => D.sparse g hg m a (by omega))
      hxy hx hy (fun u hu a b => hg _ (D.move_ok t r j U h5 hj x y hx hy ex h' u hu a b))] at hf
    have he : g (D.edge j (reg r) c) =
        -(incidence x (U.erase x)*incidence y (U.erase y)) • g (D.edge t (reg r) c) := by
      unfold edge
      rw [hb',hb',show D.S t = _ from ex.symm,h'.symm]
      generalize incidence x _ = a at *
      generalize incidence y _ = b at *
      have h := congrArg (fun z => b • z) hf
      simp only [smul_add,smul_smul,s2,one_smul,smul_zero] at h
      rw [add_comm,add_eq_zero_iff_eq_neg] at h
      rw [h,← neg_smul]; congr 1; ring
    unfold incoming outgoing
    rw [ce]
    unfold read Blocks.Frame.pair
    unfold edge c at he
    rw [hb',hb'] at he ⊢
    rw [he]
    split <;> simp
  · refine ⟨1,by decide,?_⟩
    intro r
    have eq : D.S j = D.S t := by unfold S; rw [hj,hS]
    have hb' : D.b j c = D.b t c := by unfold b c; rw [hj,D.col]; exact hb
    have hn : D.b t (reg r) ≠ D.b j (reg r) := by
      have he := D.idx.injective.ne (rc r)
      unfold c at he;rw [D.col] at he
      unfold b; rw [hj]; exact (hne _ he).symm
    have h₁ := D.separate (a:=j) (t:=t) (rc r)
    have h₂ := D.separate (a:=t) (t:=t) (rc r)
    refine ⟨D.F.face (D.S t) {D.b t (reg r),D.b j (reg r),D.b t c},?_,D.F.bot_notMem _ _,?_⟩
    · rw [D.F.face_card,D.L.card_eq _ t.isLt,card_eq_three.mpr ⟨_,_,_,hn,h₂,h₁,rfl⟩]
    intro H _ g hg hf
    have hz : g (D.F.face (D.S t) {D.b t (reg r),D.b j (reg r)}) = 0 := by
      apply hg
      rintro ⟨⟨a,u⟩,he⟩
      have h := (D.F.face_inj he).2
      rcases Blocks.Setup.pair_cases hn h with ⟨m,l⟩|⟨m,l⟩ <;>
        exact (D.gate a).valid u ((D.read_col m).trans (D.read_col l).symm)
    rw [D.F.facetSum_tri g (fun m v hv => D.sparse g hg m v (by omega)) hn h₁ h₂,
      D.F.pair_symm g (fun v => D.sparse g hg _ _ (by simp)) (D.b t (reg r)),
      add_neg_eq_zero] at hf
    have z : D.F.pair g (D.S t) (D.b t (reg r)) (D.b j (reg r)) = 0 := by
      simp [Blocks.Frame.pair,hz]
    rw [z,zero_add] at hf
    unfold incoming outgoing read
    rw [ce,eq,one_smul]
    unfold c at hb' hf
    rwa [hb']
end Tape
end Film
end
#print axioms Film.Tape.transport
