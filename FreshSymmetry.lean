module
public import FreshTest
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Long
open OB.Rim.Short
variable {k h m : ℕ}
open OB.Switch
variable (w : D k → Bool)

theorem flip_chord (e : Keys k h) :
    (board k h).live (phi w (endpoints e).1) (phi w (endpoints e).2) := by
  rcases e with ⟨i,t⟩|⟨i,t⟩|p
  · cases hw : w i
    · refine ⟨.inl (i,t),?_⟩
      fin_cases t <;> simp [board,endpoints,de,touches,A,B,C,Zt,Dt,Short.pub,phi,hw]
    refine ⟨.inl (i,switchCol t),?_⟩
    fin_cases t <;> simp [board,endpoints,de,touches,A,B,C,Zt,Dt,Short.pub,phi,hw,switchCol]
  · refine ⟨.inr (.inl (i,t)),?_⟩
    fin_cases t <;> exact Or.inl ⟨rfl,rfl⟩
  exact ⟨.inr (.inr p),Or.inl ⟨rfl,rfl⟩⟩

theorem flip_back (x y : Nodes k h) (hxy : (board k h).live (perm w x) (perm w y)) :
    (board k h).live x y := by
  obtain ⟨e,⟨he,hf⟩|⟨he,hf⟩⟩ := hxy
  · have he' : (endpoints e).1 = phi w x := he
    have hf' : (endpoints e).2 = phi w y := hf
    simpa only [he',hf',phi2] using flip_chord w e
  have he' : (endpoints e).1 = phi w y := he
  have hf' : (endpoints e).2 = phi w x := hf
  apply ((board k h).live_flip).mpr
  simpa only [he',hf',phi2] using flip_chord w e

theorem inactive (x y : D k → Bool) (S : Finset (Nodes k h)) :
    ∑ p : (board k h).Dead, present S ((board k h).fill (faces x false) (.inr p)) =
    ∑ p : (board k h).Dead, present (flip w S) ((board k h).fill (faces y false) (.inr p)) := by
  obtain ⟨σ,hσ⟩ := Edges.complement_perm (board k h) (perm w) rfl (flip_back w)
  apply Fintype.sum_equiv σ
  intro p
  simp only [Edges.fill,product]
  have hO : bit (flip w S) O = bit S O := fixed w S _
  rcases hσ p with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,bit_perm,bit_perm,hO]
  rw [a,b,bit_perm,bit_perm,hO]
  ring

theorem other (S : Finset (Nodes k h)) (x y : D k → Bool)
    (r : (Fin k × Fin 5) ⊕ ((D k × Bool) ⊕ (Fin k ⊕ (Fin (k+1+h) ⊕ Bool)))) :
    present S (faces x false (.inr r)) =
      present (flip w S) (faces y false (.inr r)) := by
  have ep (i : Fin (h+1)) : ∃ p, (lastV i : Nodes k h) = .inl p := by
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ i => simp [lastV,tailV,Short.pad,Short.pub]
  rcases r with ⟨i,j⟩|⟨i,b⟩|i|i|b
  · fin_cases j <;> exact external w S _ _ _
  · cases b <;> exact external w S _ _ _
  · exact external w S _ _ _
  · cases i using Fin.addCases with
    | left j =>
      simp only [faces,Fin.addCases_left]
      exact external w S _ _ _
    | right j =>
      obtain ⟨p,hp⟩ := ep j.succ
      obtain ⟨q,hq⟩ := ep j.castSucc
      simp only [faces,Fin.addCases_right,hp,hq]
      exact external w S _ _ _
  cases b
  · exact external w S _ _ _
  obtain ⟨p,hp⟩ := ep (Fin.last h)
  simp only [faces,hp,Bool.false_eq_true,↓reduceIte]
  exact external w S _ _ _

end OB.Rim.Long
end
#print axioms OB.Rim.Long.inactive
#print axioms OB.Rim.Long.other
