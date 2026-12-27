import FreshVertices
open Matrix
open scoped Classical
namespace KSProbe.BT.Independent
noncomputable section


abbrev touches (a : Old) (m : Mid) := cosetGraph.Adj (.inl a) (.inr m)
def length (a : Old) := depth (phi a)

theorem same_flag {g h : Gam} (h₁ : (g:Old) = (h:Old))
    (h₂ : ((g*zG:Gam):Old) = ((h*zG:Gam):Old)) : (g:Mid) = (h:Mid) := by
  have ht := mkO_eq.mp h₁
  have hu := mkO_eq.mp h₂
  rw [_root_.mul_inv_rev,inv_eq_of_mul_eq_one_left zG_sq,
    ← mul_assoc, mul_assoc zG (g⁻¹)] at hu
  have finite : ∀ A ∈ OList, rotM (diag 0) * A * rotM (diag 0) ∈ OList → A ∈ KList 0 :=
    by decide +kernel
  apply mkD_eq.mpr
  left
  exact (mem_Kline_iff _ _).mpr (finite _ ((mem_Octa_iff _).mp ht) ((mem_Octa_iff _).mp hu))

theorem ends_ne (g : Gam) : (g:Old) ≠ ((g*zG:Gam):Old) := by
  intro h
  have h' := mkO_eq.mp h
  rw [inv_mul_cancel_left] at h'
  exact z_not_mem_Octa h'

theorem ends_length (g : Gam) : length (g:Old) ≠ length ((g*zG:Gam):Old) :=
  depth_ne (step g 0)

variable {a b : Old} {m n : Mid}

theorem oriented (ha : touches a m) (hb : touches b m) (hn : a ≠ b) :
    ∃ g : Gam, m = (g:Mid) ∧ a = (g:Old) ∧ b = ((g*zG:Gam):Old) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective m
  rcases (neighbors_mid g a).mp ha with h|h <;> rcases (neighbors_mid g b).mp hb with k|k
  · exact (hn (h.trans k.symm)).elim
  · exact ⟨g,rfl,h,k⟩
  · refine ⟨g*zG,mkD_eq.mpr ?_,h,by rw [mul_assoc,zG_sq,mul_one,k]⟩
    rw [inv_mul_cancel_left]
    exact Or.inr (by rw [zG_coe,z_sq]; exact K.one_mem)
  exact (hn (h.trans k.symm)).elim

theorem one_mid (ha : touches a m) (hb : touches b m) (hn : a ≠ b)
    (ha' : touches a n) (hb' : touches b n) : m = n := by
  obtain ⟨g,rfl,rfl,rfl⟩ := oriented ha hb hn
  obtain ⟨h,rfl,h₁,h₂⟩ := oriented ha' hb' hn
  exact same_flag h₁ h₂

def midpointLength (m : Mid) : ℕ :=
  let g := (QuotientGroup.mk_surjective m).choose
  length (g:Old) + length ((g*zG:Gam):Old)

theorem mid_sum (ha : touches a m) (hb : touches b m) (hn : a ≠ b) :
    midpointLength m = length a + length b := by
  let g := (QuotientGroup.mk_surjective m).choose
  have hg : (g:Mid) = m := (QuotientGroup.mk_surjective m).choose_spec
  change length (g:Old) + length ((g*zG:Gam):Old) = _
  rw [← hg] at ha hb
  rcases (neighbors_mid g a).mp ha with h|h <;> rcases (neighbors_mid g b).mp hb with k|k
  · exact (hn (h.trans k.symm)).elim
  · rw [h,k]
  · rw [h,k,add_comm]
  exact (hn (h.trans k.symm)).elim

theorem other (h : touches a m) : ∃ b, touches b m ∧ a ≠ b ∧ length a ≠ length b := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective m
  rcases (neighbors_mid g a).mp h with rfl|rfl
  · exact ⟨_,(neighbors_mid g _).mpr (Or.inr rfl),ends_ne g,ends_length g⟩
  exact ⟨_,(neighbors_mid g _).mpr (Or.inl rfl),(ends_ne g).symm,(ends_length g).symm⟩

#print axioms one_mid
#print axioms mid_sum
end
end KSProbe.BT.Independent
