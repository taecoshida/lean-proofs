import Separate

/- Adapted from the MIT-licensed line-sum-palomar four-letter construction
   (Tae Coshida, 2026). Here the number of slots equals the alphabet size. -/
namespace GQ.Direct
open Q4 (Supported Primitive Magnitudes code code_separates)
open GQ.Star
variable {m : ℕ}
@[simp] theorem val2 : (2 : Fin (m+4)).val = 2 := by rfl
@[simp] theorem val3 : (3 : Fin (m+4)).val = 3 := by rfl
@[simp] theorem ne02 : (0 : Fin (m+4)) ≠ 2 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 2 at this; omega
@[simp] theorem ne03 : (0 : Fin (m+4)) ≠ 3 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 3 at this; omega
@[simp] theorem ne12 : (1 : Fin (m+4)) ≠ 2 := by intro h; have := congrArg Fin.val h; change (1 : ℕ) = 2 at this; omega
@[simp] theorem ne13 : (1 : Fin (m+4)) ≠ 3 := by intro h; have := congrArg Fin.val h; change (1 : ℕ) = 3 at this; omega
@[simp] theorem ne20 : (2 : Fin (m+4)) ≠ 0 := by intro h; have := congrArg Fin.val h; change (2 : ℕ) = 0 at this; omega
@[simp] theorem ne21 : (2 : Fin (m+4)) ≠ 1 := by intro h; have := congrArg Fin.val h; change (2 : ℕ) = 1 at this; omega
@[simp] theorem ne23 : (2 : Fin (m+4)) ≠ 3 := by intro h; have := congrArg Fin.val h; change (2 : ℕ) = 3 at this; omega
@[simp] theorem ne30 : (3 : Fin (m+4)) ≠ 0 := by intro h; have := congrArg Fin.val h; change (3 : ℕ) = 0 at this; omega
@[simp] theorem ne31 : (3 : Fin (m+4)) ≠ 1 := by intro h; have := congrArg Fin.val h; change (3 : ℕ) = 1 at this; omega
@[simp] theorem ne32 : (3 : Fin (m+4)) ≠ 2 := by intro h; have := congrArg Fin.val h; change (3 : ℕ) = 2 at this; omega

abbrev Addr (m R V : ℕ) := (Fin (Nat.clog 2 R+1) ⊕ Fin (Nat.clog 2 V+1)) ⊕ (Fin (Nat.clog 2 (m+4)+1) ⊕ Fin 2)

def blo (b : Bool) : Fin (m+4) := if b then 2 else 0
def bhi (b : Bool) : Fin (m+4) := if b then 3 else 1

def InBox {I : Type*} (lo hi x : Grid (m+4) I) : Prop := ∀ i, x i = lo i ∨ x i = hi i

theorem bit_ne (b : Bool) : blo (m:=m) b ≠ bhi b := by cases b <;> simp [blo,bhi]

theorem bit_disjoint {a b : Bool} (h : a ≠ b) (x : Fin (m+4))
    (ha : x = blo a ∨ x = bhi a) (hb : x = blo b ∨ x = bhi b) : False := by
  rcases ha with rfl|rfl <;> cases a <;> cases b <;> simp_all [blo,bhi]

theorem bit_lo_neutral (b : Bool) : blo (m:=m) b = 0 ∨ blo (m:=m) b = 2 := by cases b <;> simp [blo]

theorem bit_neutral_inter {b : Bool} {x : Fin (m+4)}
    (h : x = blo b ∨ x = bhi b) (hx : x = 0 ∨ x = 2) : x = blo b := by
  rcases h with rfl|rfl <;> cases b <;> simp_all [blo,bhi]

variable {R V : ℕ}

noncomputable def rlo (r : Fin R) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (blo ∘ code R r) (fun _ => 0)) (fun _ => 0)

noncomputable def rhi (r : Fin R) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (bhi ∘ code R r) (fun _ => 2)) (Sum.elim (fun _ => 2) (fun _ => 1))

noncomputable def vlo (v : Fin V) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (fun _ => 0) (blo ∘ code V v)) (Sum.elim (fun _ => 0) (fun _ => 2))

noncomputable def vhi (v : Fin V) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (fun _ => 2) (bhi ∘ code V v)) (Sum.elim (fun _ => 2) (fun _ => 3))

noncomputable def hlo (r : Fin R) (v : Fin V) (j : Fin (m+4)) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (blo ∘ code R r) (blo ∘ code V v)) (Sum.elim (blo ∘ code (m+4) j) (fun _ => 0))

noncomputable def hhi (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (bhi ∘ code R r) (bhi ∘ code V v)) (Sum.elim (bhi ∘ code (m+4) j) (fun i => if i = 0 then 2 else if b then 3 else 2))

theorem r_ne (r : Fin R) (i : Addr m R V) : rlo r i ≠ rhi r i := by
  rcases i with (i|i)|(i|i)
  · exact bit_ne _
  all_goals norm_num [rlo,rhi,vlo,vhi]

theorem v_ne (v : Fin V) (i : Addr m R V) : vlo v i ≠ vhi v i := by
  rcases i with (i|i)|(i|i)
  · norm_num [vlo,vhi]
  · exact bit_ne _
  all_goals norm_num [rlo,rhi,vlo,vhi]

theorem h_ne (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) (i : Addr m R V) :
    hlo r v j i ≠ hhi r v j b i := by
  rcases i with (i|i)|(i|i)
  · exact bit_ne _
  · exact bit_ne _
  · exact bit_ne _
  · fin_cases i <;> cases b <;> norm_num [hlo,hhi]

def TwoMasks {I : Type*} (lo hi lo' hi' : Grid (m+4) I) : Prop :=
  ∃ i j, i ≠ j ∧ (∀ t : Fin (m+4), (t = lo i ∨ t = hi i) → (t = lo' i ∨ t = hi' i) → False) ∧
    (∀ t : Fin (m+4), (t = lo j ∨ t = hi j) → (t = lo' j ∨ t = hi' j) → False)

theorem twoMasks_symm {I : Type*} {lo hi lo' hi' : Grid (m+4) I} (h : TwoMasks lo hi lo' hi') : TwoMasks lo' hi' lo hi := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  exact ⟨i,j,hij,fun t a b => hi t b a, fun t a b => hj t b a⟩

theorem rr_sep {r r' : Fin R} (h : r ≠ r') : TwoMasks (m:=m) (rlo (V:=V) r) (rhi r) (rlo r') (rhi r') := by
  obtain ⟨i,j,hn,hi,hj⟩ := code_separates h
  exact ⟨.inl (.inl i),.inl (.inl j),by simpa using hn,bit_disjoint hi,bit_disjoint hj⟩

theorem vv_sep {v v' : Fin V} (h : v ≠ v') : TwoMasks (m:=m) (vlo (R:=R) v) (vhi v) (vlo v') (vhi v') := by
  obtain ⟨i,j,hn,hi,hj⟩ := code_separates h
  exact ⟨.inl (.inr i),.inl (.inr j),by simpa using hn,bit_disjoint hi,bit_disjoint hj⟩

theorem rv_sep (r : Fin R) (v : Fin V) : TwoMasks (m:=m) (rlo r) (rhi r) (vlo v) (vhi v) := by
  refine ⟨.inr (.inr 0),.inr (.inr 1),by intro h; have := Sum.inr.inj (Sum.inr.inj h); exact (by decide : (0:Fin 2) ≠ 1) this,?_,?_⟩ <;> intro t ht ht' <;> rcases ht with rfl|rfl <;> simp_all [rlo,rhi,vlo,vhi]

theorem hh_sep {r r' : Fin R} {v v' : Fin V} {j j' : Fin (m+4)} {b b' : Bool}
    (h : r ≠ r' ∨ j ≠ j') : TwoMasks (hlo r v j) (hhi r v j b) (hlo r' v' j') (hhi r' v' j' b') := by
  rcases h with hr|hj
  · obtain ⟨i,k,hn,hi,hk⟩ := code_separates hr
    exact ⟨.inl (.inl i),.inl (.inl k),by simpa using hn,bit_disjoint hi,bit_disjoint hk⟩
  · obtain ⟨i,k,hn,hi,hk⟩ := code_separates hj
    exact ⟨.inr (.inl i),.inr (.inl k),fun he => hn (Sum.inl.inj (Sum.inr.inj he)),bit_disjoint hi,bit_disjoint hk⟩

theorem hr_eq {r r' : Fin R} {v : Fin V} {j : Fin (m+4)} {b : Bool}
    {x : Grid (m+4) (Addr m R V)} (hh : InBox (hlo r v j) (hhi r v j b) x)
    (hr : InBox (rlo r') (rhi r') x) : r = r' := by
  by_contra hn
  obtain ⟨i,_,_,hi,_⟩ := code_separates hn
  exact bit_disjoint hi _ (hh (.inl (.inl i))) (hr (.inl (.inl i)))

theorem hv_eq {r : Fin R} {v v' : Fin V} {j : Fin (m+4)} {b : Bool}
    {x : Grid (m+4) (Addr m R V)} (hh : InBox (hlo r v j) (hhi r v j b) x)
    (hv : InBox (vlo v') (vhi v') x) : v = v' := by
  by_contra hn
  obtain ⟨i,_,_,hi,_⟩ := code_separates hn
  exact bit_disjoint hi _ (hh (.inl (.inr i))) (hv (.inl (.inr i)))

noncomputable def rmeet (r : Fin R) (v : Fin V) (j : Fin (m+4)) : Grid (m+4) (Addr m R V) := hlo r v j
noncomputable def vmeet (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) : Grid (m+4) (Addr m R V) :=
  Sum.elim (Sum.elim (blo ∘ code R r) (blo ∘ code V v)) (Sum.elim (blo ∘ code (m+4) j) (fun i => if i = 0 then 2 else if b then 3 else 2))

theorem rmeet_r (r : Fin R) (v : Fin V) (j : Fin (m+4)) : InBox (rlo r) (rhi r) (rmeet r v j) := by
  intro i
  rcases i with (i|i)|(i|i)
  · exact Or.inl rfl
  · exact bit_lo_neutral _
  · exact bit_lo_neutral _
  · exact Or.inl rfl

theorem rmeet_h (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    InBox (hlo r v j) (hhi r v j b) (rmeet r v j) := fun _ => Or.inl rfl

theorem vmeet_v (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    InBox (vlo v) (vhi v) (vmeet r v j b) := by
  intro i
  rcases i with (i|i)|(i|i)
  · exact bit_lo_neutral _
  · exact Or.inl rfl
  · exact bit_lo_neutral _
  · fin_cases i <;> cases b <;> norm_num [hlo,hhi,vlo,vhi,vmeet]

theorem vmeet_h (r : Fin R) (v : Fin V) (j : Fin (m+4)) (b : Bool) :
    InBox (hlo r v j) (hhi r v j b) (vmeet r v j b) := by
  intro i
  rcases i with (i|i)|(i|i) <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem hr_fixed {r : Fin R} {v : Fin V} {j : Fin (m+4)} {b : Bool} {x : Grid (m+4) (Addr m R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hr : InBox (rlo r) (rhi r) x) :
    ∀ i, ((rlo r i = hlo r v j i) ∧ (rhi r i = hhi r v j b i)) ∨ x i = rmeet r v j i := by
  intro i
  rcases i with (i|i)|(i|i)
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (bit_neutral_inter (hh _) (hr _))
  · exact Or.inr (bit_neutral_inter (hh _) (hr _))
  · refine Or.inr ?_
    have a := hh (Sum.inr (Sum.inr i))
    have c := hr (Sum.inr (Sum.inr i))
    generalize x (Sum.inr (Sum.inr i)) = z at *
    fin_cases i <;> cases b <;> rcases a with rfl|rfl <;> simp_all [hlo,hhi,rlo,rhi,rmeet]

theorem hv_fixed {r : Fin R} {v : Fin V} {j : Fin (m+4)} {b : Bool} {x : Grid (m+4) (Addr m R V)}
    (hh : InBox (hlo r v j) (hhi r v j b) x) (hv : InBox (vlo v) (vhi v) x) :
    ∀ i, ((vlo v i = hlo r v j i) ∧ (vhi v i = hhi r v j b i)) ∨ x i = vmeet r v j b i := by
  intro i
  rcases i with (i|i)|(i|i)
  · exact Or.inr (bit_neutral_inter (hh _) (hv _))
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (bit_neutral_inter (hh _) (hv _))
  · refine Or.inr ?_
    have a := hh (Sum.inr (Sum.inr i))
    have c := hv (Sum.inr (Sum.inr i))
    generalize x (Sum.inr (Sum.inr i)) = z at *
    fin_cases i <;> cases b <;> rcases a with rfl|rfl <;> simp_all [hlo,hhi,vlo,vhi,vmeet]

theorem addr_card (R V : ℕ) : Fintype.card (Addr m R V) = Nat.clog 2 R + 1 + (Nat.clog 2 V + 1) + (Nat.clog 2 (m+4)+1+2) := by
  simp [Addr,Fintype.card_sum]
end GQ.Direct
