module
public import Wide
@[expose] public section

/-! The two ports of each interval give the independent face exchanges
of Theorem 1.2(iv). At the level of generators the input disappears
and the output is enabled. The corresponding cone faces move oppositely. -/
open Finset
namespace HomotopyTypes.Blocks.Setup
variable {V : Type} [LinearOrder V] [Fintype V] [OrderBot V] {s k N : ℕ} {A : Type} [LinearOrder A]
  {ι : Type} {D : Setup V s k N A ι}

section
variable (D : Setup V s k N A ι)
def port (i : ι) (t : ℕ) (x y : Aux) :=
  D.F.face (D.S i t) {D.b i t x, D.b i t y}
def entry (i : ι) := D.port i 0 .a (.col (D.c i 0))
def output (i : ι) := D.port i (D.ℓ i - 1) .b (.col (D.d i (D.ℓ i - 1)))
def switched (J : Set ι) := (D.R \ D.entry '' J) ∪ D.output '' J
open Classical in
noncomputable def orderAt (J : Set ι) (i : ι) : ℕ := if i ∈ J then 1 else D.m i
end
variable {J : Set ι}
omit [Fintype V] in
theorem wide_decode {i i' : ι} {t t' : ℕ} {x y x' y' : Aux} (h : D.wideAt i t x y)
    (h' : D.wideAt i' t' x' y') (e : D.port i t x y = D.port i' t' x' y') :
    i = i' ∧ t = t' ∧ x = x' ∧ y = y' := by
  obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := decode_pair h.1 h'.1 h'.2.ne e
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd h'.2 h.2.asymm

omit [Fintype V] in
theorem extend_live {i : ι} {t : ℕ} {x y : Aux} (h : D.LiveAt i t x y) : D.wideAt i t x y := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨h1,?_⟩
  cases x <;> cases y <;> simp only [Live] at * <;> tauto

omit [Fintype V] in
theorem entry_live (D : Setup V s k N A ι) (i : ι) : D.LiveAt i 0 .a (.col (D.c i 0)) :=
  ⟨D.ℓ_pos i, by simp [Live]⟩

omit [Fintype V] in
theorem output_live (D : Setup V s k N A ι) (i : ι) :
    D.wideAt i (D.ℓ i - 1) .b (.col (D.d i (D.ℓ i - 1))) :=
  ⟨by have := D.ℓ_pos i; omega, by simp [Live]⟩

omit [Fintype V] in
theorem entry_mem (D : Setup V s k N A ι) (i : ι) : D.entry i ∈ D.R :=
  ⟨i,0,_,_,D.entry_live i,rfl⟩

omit [Fintype V] in
theorem output_out (D : Setup V s k N A ι) (i : ι) : D.output i ∉ D.R := by
  rintro ⟨j,t,x,y,h,e⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := wide_decode (D.output_live i) (extend_live h) e
  have hne := (c_ne_d h.1).symm
  have hl := D.ℓ_pos i
  have hp := h.2
  simp [Live, hne, Nat.sub_add_cancel hl] at hp

omit [Fintype V] in
theorem entry_inj (D : Setup V s k N A ι) : Function.Injective D.entry :=
  fun i j e => (wide_decode (extend_live (D.entry_live i)) (extend_live (D.entry_live j)) e).1

omit [Fintype V] in
theorem output_inj (D : Setup V s k N A ι) : Function.Injective D.output :=
  fun i j e => (wide_decode (D.output_live i) (D.output_live j) e).1

omit [Fintype V] in
theorem support_wide (D : Setup V s k N A ι) (J : Set ι) : D.switched J ⊆ D.wide := by
  rintro q (⟨⟨i,t,x,y,h,rfl⟩,_⟩|⟨i,_,rfl⟩)
  · exact ⟨_,_,_,_,extend_live h,rfl⟩
  · exact ⟨_,_,_,_,D.output_live i,rfl⟩

omit [Fintype V] in
theorem wide_spec {q : Finset V} (h : q ∈ D.wide) : ⊥ ∉ q ∧ q.card = k + 2 := by
  obtain ⟨i,t,x,y,h,rfl⟩ := h
  refine ⟨D.F.bot_notMem _ _,?_⟩
  rw [D.F.face_card,S_card h.1,card_pair (b_ne h.2.ne)]

omit [Fintype V] in
theorem entry_off {i : ι} (hi : i ∈ J) : D.entry i ∉ D.switched J := by
  rintro (⟨_,h⟩|⟨j,_,e⟩)
  · exact h ⟨i,hi,rfl⟩
  · exact D.output_out j (e.symm ▸ D.entry_mem i)

omit [Fintype V] in
theorem output_off {i : ι} (hi : i ∉ J) : D.output i ∉ D.switched J := by
  rintro (⟨h,_⟩|⟨j,h,e⟩)
  · exact D.output_out i h
  · exact hi (D.output_inj e ▸ h)

omit [Fintype V] in
theorem wide_split {q : Finset V} (hq : q ∈ D.wide) :
    q ∈ D.R ∨ ∃ i, D.output i = q := by
  obtain ⟨i,t,x,y,⟨ht,h⟩,rfl⟩ := hq
  by_cases hl : Live (D.c i t) (D.d i t) (D.θ i t) (t+1 = D.ℓ i) x y
  · exact .inl ⟨i,t,x,y,⟨ht,hl⟩,rfl⟩
  right
  refine ⟨i,?_⟩
  cases x <;> cases y <;> simp only [Live] at h hl <;> try contradiction
  rename_i c
  obtain ⟨e,he⟩ : c = D.d i t ∧ t+1 = D.ℓ i := by tauto
  subst c
  unfold output port
  rw [show D.ℓ i - 1 = t by omega]

theorem switched_size [Finite ι] (D : Setup V s k N A ι) (J : Set ι) :
    (D.switched J).ncard = D.R.ncard := by
  have hs : D.entry '' J ⊆ D.R := by rintro _ ⟨i,_,rfl⟩; exact D.entry_mem i
  have hd : Disjoint (D.R \ D.entry '' J) (D.output '' J) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨i,_,rfl⟩
    exact D.output_out i h.1
  unfold switched
  rw [Set.ncard_union_eq hd, D.output_inj.injOn.ncard_image,
      ← (D.entry_inj.injOn (s := J)).ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hs


end HomotopyTypes.Blocks.Setup
