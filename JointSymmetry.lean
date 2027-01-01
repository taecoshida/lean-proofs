module
public import JointCounts
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

open OB.Switch
open scoped OB.Rim.Short
variable (w : D k → Bool)
def switchOut : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | j => j

omit [DecidableEq I] in
theorem flip_chord (e : E k h) :
    (board k h).live (phi w (ends e).1) (phi w (ends e).2) := by
  rcases e with ⟨i,t⟩|⟨i,t⟩|⟨x,r⟩|p|p|p
  · cases hw : w i
    · refine ⟨.inl (i,t),?_⟩
      fin_cases t <;> simp [board,ends,de,touches,A,B,C,Zt,Dt,pub,phi,hw]
    refine ⟨.inl (i,Short.switchCol t),?_⟩
    fin_cases t <;> simp [board,ends,de,touches,A,B,C,Zt,Dt,pub,phi,hw,Short.switchCol]
  · refine ⟨.inr (.inl (i,t)),?_⟩
    fin_cases t <;> exact Or.inl ⟨rfl,rfl⟩
  · cases hw : w x.1
    · refine ⟨.inr (.inr (.inl (x,r))),?_⟩
      fin_cases r <;> simp [board,ends,xe,touches,A,B,C,Dt,U,aux,pub,phi,hw]
    refine ⟨.inr (.inr (.inl (x,switchOut r))),?_⟩
    fin_cases r <;> simp [board,ends,xe,touches,A,B,C,Dt,U,aux,pub,phi,hw,switchOut]
  · exact ⟨.inr (.inr (.inr (.inl p))),Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inl p)))),Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨.inr (.inr (.inr (.inr (.inr p)))),Or.inl ⟨rfl,rfl⟩⟩

omit [DecidableEq I] in
theorem flip_back (x y : V k h) (hxy : (board k h).live (perm w x) (perm w y)) :
    (board k h).live x y := by
  obtain ⟨e,⟨he,hf⟩|⟨he,hf⟩⟩ := hxy
  · have he' : (ends e).1 = phi w x := he
    have hf' : (ends e).2 = phi w y := hf
    simpa only [he',hf',phi2] using flip_chord w e
  have he' : (ends e).1 = phi w y := he
  have hf' : (ends e).2 = phi w x := hf
  apply ((board k h).live_flip).mpr
  simpa only [he',hf',phi2] using flip_chord w e

omit [Fintype I] in
theorem bit_perm (S : Finset (V k h)) (v : V k h) : bit (flip w S) (perm w v) = bit S v := by
  change bit (flip w S) (phi w v) = _
  simp [bit,mem_flip,phi2]

theorem inactive (x y : D k → Bool) (S : Finset (V k h)) :
    ∑ p : (board k h).Dead, present S ((board k h).fill (form x false) (.inr p)) =
    ∑ p : (board k h).Dead, present (flip w S) ((board k h).fill (form y false) (.inr p)) := by
  obtain ⟨σ,hσ⟩ := Edges.complement_perm (board k h) (perm w) rfl (flip_back w)
  apply Fintype.sum_equiv σ
  intro p
  simp only [Edges.fill,product]
  have hO : bit (flip w S) O = bit S O := fixed w S _
  rcases hσ p with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,bit_perm,bit_perm,hO]
  rw [a,b,bit_perm,bit_perm,hO]
  ring

omit [Fintype I] in
theorem external (S : Finset (V k h)) (v₁ v₂ v₃ : Public k h) :
    present S (.inl v₁,.inl v₂,.inl v₃) =
    present (flip w S) (.inl v₁,.inl v₂,.inl v₃) := by
  rw [product,product,fixed,fixed,fixed]

theorem route_match (S : Finset (V k h)) (i : I) (t : Route k h) :
    present S (Q i,walk i t) = present (flip w S) (Q i,walk i t) := by
  have ex (s : Slots k h) : ∃ p, exitV i s = (.inl p : V k h) := by
    unfold exitV
    cases (line i).next s <;> exact ⟨_,rfl⟩
  rcases t with ⟨u,r⟩|⟨a,r⟩|b
  · obtain ⟨p,hp⟩ := ex (.inl u)
    by_cases e : u.1 = i <;> fin_cases r <;>
      simp [walk,digitStep,e,hp] <;> exact external w S _ _ _
  · obtain ⟨p,hp⟩ := ex (.inr (.inl a))
    fin_cases r <;> simp [walk,sideStep,hp] <;> exact external w S _ _ _
  obtain ⟨p,hp⟩ := ex (.inr (.inr b))
  simp only [walk,hp]
  exact external w S _ _ _

theorem other (S : Finset (V k h)) (x y : D k → Bool)
    (r : (I × I) ⊕ (I × I) ⊕ (I × Route k h) ⊕ I) :
    present S (form x false (.inr (.inr (.inr r)))) =
    present (flip w S) (form y false (.inr (.inr (.inr r)))) := by
  rcases r with ⟨i,j⟩|⟨i,j⟩|⟨i,t⟩|i
  · exact external w S _ _ _
  · simp only [form,fanFace]
    cases (path i).next j <;> exact external w S _ _ _
  · exact route_match w S i t
  exact external w S _ _ _
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.inactive
#print axioms OB.Rim.Joint.other
