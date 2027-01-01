module
public import JointSites
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace OB.Rim.Joint
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {h : ℕ}

def de (i : D k) : Fin 10 → V k h × V k h
  | 0 => (A i,B i)
  | 1 => (A i,C i)
  | 2 => (A i,Dt i)
  | 3 => (B i,C i)
  | 4 => (B i,Dt i)
  | 5 => (A i,Zt i)
  | 6 => (B i,Zt i)
  | 7 => (C i,Dt i)
  | 8 => (C i,Zt i)
  | 9 => (Dt i,Zt i)


def be (u : Br k) : Fin 4 → V k h × V k h
  | 0 => (C (hi u),Dt (lo u))
  | 1 => (C (lo u),Dt (hi u))
  | 2 => (C (hi u),W (lo u))
  | 3 => (Dt (hi u),W (lo u))

def xe (x : X k) : Fin 4 → V k h × V k h
  | 0 => (A x.1,U x)
  | 1 => (B x.1,U x)
  | 2 => (C x.1,U x)
  | 3 => (Dt x.1,U x)

def ends : E k h → V k h × V k h
  | .inl (i,t) => de i t
  | .inr (.inl (u,t)) => be u t
  | .inr (.inr (.inl (x,t))) => xe x t
  | .inr (.inr (.inr (.inl (j,i)))) => (left i,right i j)
  | .inr (.inr (.inr (.inr (.inl (j,i))))) => (Q i,Hub j)
  | .inr (.inr (.inr (.inr (.inr (j,p))))) => (Q j,pub p)

def level : V k h → ℕ
  | .inr (_,false) => 1
  | .inr (_,true) => 2
  | .inl none => 0
  | .inl (some (.inl _)) => 0
  | .inl (some (.inr (.inl _))) => 1
  | .inl (some (.inr (.inr (.inl _)))) => 3
  | .inl (some (.inr (.inr (.inr (.inl _))))) => 4
  | .inl (some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (_,true)))))))))) => 6
  | .inl _ => 5

omit [Fintype I] [DecidableEq I] in
theorem lo_inj : Function.Injective (@lo I k) := by
  rintro ⟨i,t⟩ ⟨j,r⟩ he
  obtain ⟨rfl,eq⟩ := Sigma.mk.inj he
  exact congrArg (Sigma.mk i) (Fin.castSucc_injective _ (eq_of_heq eq))

omit [Fintype I] [DecidableEq I] in
theorem diff (i : Br k) : lo i ≠ hi i := by
  intro he
  have := congrArg (fun x : D k => x.2.val) he
  simp [lo,hi] at this

omit [Fintype I] [DecidableEq I] in
theorem cross (i j : Br k) (a : lo i = hi j) (b : hi i = lo j) : False := by
  have ha := congrArg (fun x : D k => x.2.val) a
  have hb := congrArg (fun x : D k => x.2.val) b
  simp [lo,hi] at ha hb
  omega

omit [DecidableEq I] in
theorem pair_unique (x y : X k) (h₀ : x.1 = y.1)
    (h₁ : (dx k).col x.2.1 x.1 = (dx k).col y.2.1 y.1) (h₂ : x.2.2 = y.2.2) : x = y := by
  rw [h₀] at h₁
  exact Prod.ext h₀ (Prod.ext ((dx k).unique _ h₁) h₂)

omit [DecidableEq I] in
theorem valid (e : E k h) : level (ends e).1 < level (ends e).2 ∧
    (ends e).1 ≠ O ∧ (ends e).2 ≠ O := by
  rcases e with ⟨i,t⟩|⟨u,t⟩|⟨x,t⟩|⟨j,i⟩|⟨j,i⟩|⟨j,p⟩
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,level,O]
  · fin_cases t <;> simp [ends,be,C,Dt,W,pub,level,O]
  · fin_cases t <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,level,O]
  · simp [ends,left,right,tip,pub,level,O]
  · simp [ends,Hub,Q,level,O]
  · rcases p with _|_|_|_|_|⟨_,_|_⟩|_ <;> simp [ends,Q,pub,level,O]

set_option maxHeartbeats 4000000 in
omit [DecidableEq I] in
theorem distinct : Function.Injective (ends (k:=k) (h:=h)) := by
  rintro (⟨i,t⟩|⟨u,t⟩|⟨x,t⟩|⟨j,i⟩|⟨j,i⟩|⟨j,p⟩) (⟨a,r⟩|⟨b,r⟩|⟨y,r⟩|⟨l,a⟩|⟨l,a⟩|⟨l,q⟩) he
  · fin_cases t <;> fin_cases r <;> simp [ends,de,A,B,C,Dt,Zt,pub] at he ⊢ <;> exact he
  · fin_cases t <;> fin_cases r <;> simp [ends,de,A,B,C,Dt,Zt,pub,be,W] at he
    all_goals obtain ⟨rfl,e⟩ := he
    all_goals first | exact (diff _ e).elim | exact (diff _ e.symm).elim
  · fin_cases t <;> fin_cases r <;> simp [ends,de,A,B,C,Dt,Zt,pub,xe,U,aux] at he
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,left,right,tip] at he
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,Hub,Q] at he
  · fin_cases t <;> simp [ends,de,A,B,C,Dt,Zt,pub,Q] at he
  · fin_cases t <;> fin_cases r <;> simp [ends,be,C,Dt,W,pub,de,A,B,Zt] at he
    all_goals obtain ⟨rfl,e⟩ := he
    all_goals first | exact (diff _ e).elim | exact (diff _ e.symm).elim
  · fin_cases t <;> fin_cases r <;> simp [ends,be,C,Dt,W,pub,-Sigma.mk.injEq] at he ⊢
    all_goals first | exact lo_inj he.1 | exact lo_inj he.2 | exact (cross _ _ he.1 he.2).elim | exact (cross _ _ he.2 he.1).elim
  · fin_cases t <;> fin_cases r <;> simp [ends,be,C,Dt,W,pub,xe,A,B,U,aux] at he
  · fin_cases t <;> simp [ends,be,C,Dt,W,pub,left,right,tip] at he
  · fin_cases t <;> simp [ends,be,C,Dt,W,pub,Hub,Q] at he
  · fin_cases t <;> simp [ends,be,C,Dt,W,pub,Q] at he
  · fin_cases t <;> fin_cases r <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,de,Zt] at he
  · fin_cases t <;> fin_cases r <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,be,W] at he
  · fin_cases t <;> fin_cases r <;> simp [ends,xe,A,B,C,Dt,U,aux,pub] at he ⊢ <;> exact pair_unique _ _ he.1 he.2.1 he.2.2
  · fin_cases t <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,left,right,tip] at he
  · fin_cases t <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,Hub,Q] at he
  · fin_cases t <;> simp [ends,xe,A,B,C,Dt,U,aux,pub,Q] at he
  · fin_cases r <;> simp [ends,left,right,tip,pub,de,A,B,C,Dt,Zt] at he
  · fin_cases r <;> simp [ends,left,right,tip,pub,be,C,Dt,W] at he
  · fin_cases r <;> simp [ends,left,right,tip,pub,xe,A,B,C,Dt,U,aux] at he
  · simp [ends,left,right,tip,pub] at he ⊢
    obtain ⟨rfl,e⟩ := he
    exact ⟨(ix I).unique _ e,rfl⟩
  · simp [ends,left,right,tip,pub,Hub,Q] at he
  · simp [ends,left,right,tip,pub,Q] at he
  · fin_cases r <;> simp [ends,Hub,Q,de,A,B,C,Dt,Zt,pub] at he
  · fin_cases r <;> simp [ends,Hub,Q,be,C,Dt,W,pub] at he
  · fin_cases r <;> simp [ends,Hub,Q,xe,A,B,C,Dt,U,aux,pub] at he
  · simp [ends,Hub,Q,left,right,tip,pub] at he
  · simp [ends,Hub,Q] at he ⊢
    exact ⟨he.2,he.1⟩
  · simp [ends,Hub,Q,pub] at he
  · fin_cases r <;> simp [ends,Q,pub,de,A,B,C,Dt,Zt] at he
  · fin_cases r <;> simp [ends,Q,pub,be,C,Dt,W] at he
  · fin_cases r <;> simp [ends,Q,pub,xe,A,B,C,Dt,U,aux] at he
  · simp [ends,Q,pub,left,right,tip] at he
  · simp [ends,Q,pub,Hub] at he
  · simp [ends,Q,pub] at he ⊢
    exact he

def board (k : I → ℕ) (h : ℕ) : Edges (E k h) (O : V k h) where
  ends := ends
  sound i := ⟨fun eq => (valid i).1.ne (congrArg level eq),(valid i).2⟩
  inj := distinct
  noflip i j eq := by
    have u := (valid i).1
    rw [eq] at u
    exact (valid j).1.not_ge u.le
end OB.Rim.Joint
end
#print axioms OB.Rim.Joint.board
