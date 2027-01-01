module
/-
PHYSICS-NOGO-C01-LEAN-001 R2 — the coset tree of `Γ = SO₃(ℤ[1/6])`.

Vertices: `Γ/O ⊔ Γ/D`.  A coset `aO` and a coset `bD` are adjacent if they have a common
element.  The file proves that this graph is a tree and that it satisfies every field of the
structure `ArithmeticTree` of R1.  No quaternions, `3`-adic numbers or Bruhat–Tits theory
are used.
-/
public import PHYSICS_NOGO_C01_LEAN_R2_HEIGHT
@[expose] public section


open Matrix SimpleGraph

namespace KSProbe

/-! ## A criterion for trees -/

section Criterion
variable {V : Type*} {T : SimpleGraph V}

/-- A graph with a height function is a tree if adjacent vertices have different heights,
every vertex except `x₀` has a lower neighbor, and lower neighbors are unique. -/
theorem isTree_of_height (h : V → ℕ) (x₀ : V)
    (hne : ∀ x y, T.Adj x y → h x ≠ h y)
    (hlow : ∀ v, v ≠ x₀ → ∃ u, T.Adj v u ∧ h u < h v)
    (huniq : ∀ v u u', T.Adj v u → T.Adj v u' → h u < h v → h u' < h v → u = u') :
    T.IsTree := by
  classical
  have hreach : ∀ n v, h v = n → T.Reachable v x₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hx : v = x₀
      · rw [hx]
      · obtain ⟨u, hu, hlt⟩ := hlow v hx
        exact hu.reachable.trans (ih _ (by omega) u rfl)
  have hconn : T.Connected :=
    { preconnected := fun u v => (hreach _ u rfl).trans (hreach _ v rfl).symm
      nonempty := ⟨x₀⟩ }
  refine ⟨hconn, ?_⟩
  -- a cycle would have two different lower neighbors at a highest vertex
  intro v c hc
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image h
    ⟨v, by simp⟩
  rw [List.mem_toFinset] at hm
  have hc' : (c.rotate m hm).IsCycle := hc.rotate hm
  have hsub : ∀ w ∈ (c.rotate m hm).support, h w ≤ h m := by
    intro w hw
    apply hmax
    rw [List.mem_toFinset]
    exact (Walk.mem_support_rotate_iff c m hm).1 hw
  have hnil : ¬ (c.rotate m hm).Nil := hc'.not_nil
  have a1 := (c.rotate m hm).adj_snd hnil
  have a2 := ((c.rotate m hm).adj_penultimate hnil).symm
  have b1 := hsub _ (Walk.getVert_mem_support _ 1)
  have b2 := hsub _ (Walk.getVert_mem_support _ ((c.rotate m hm).length - 1))
  have c1 := hne _ _ a1
  have c2 := hne _ _ a2
  exact hc'.snd_ne_penultimate (huniq m _ _ a1 a2 (lt_of_le_of_ne b1 c1.symm)
    (lt_of_le_of_ne b2 c2.symm))

end Criterion

/-! ## The graph -/

/-- `O` as a subgroup of `Γ`. -/
abbrev OG : Subgroup Gam := Octa.subgroupOf Gam
/-- `D` as a subgroup of `Γ`. -/
abbrev DG : Subgroup Gam := Dih.subgroupOf Gam

/-- Vertices: cosets of `O` (old vertices) and cosets of `D` (midpoints). -/
abbrev CV := (Gam ⧸ OG) ⊕ (Gam ⧸ DG)

/-- `Γ` acts on `Γ/O` by left multiplication. -/
instance actO : MulAction Gam (Gam ⧸ OG) := MulAction.quotient Gam OG
/-- `Γ` acts on `Γ/D` by left multiplication. -/
instance actD : MulAction Gam (Gam ⧸ DG) := MulAction.quotient Gam DG
/-- `Γ` acts on the vertices by left multiplication. -/
instance actCV : MulAction Gam CV where
  smul g x := x.map (g • ·) (g • ·)
  one_smul x := by
    rcases x with a | b
    · exact congrArg Sum.inl (one_smul Gam a)
    · exact congrArg Sum.inr (one_smul Gam b)
  mul_smul g h x := by
    rcases x with a | b
    · exact congrArg Sum.inl (mul_smul g h a)
    · exact congrArg Sum.inr (mul_smul g h b)

/-- `z` as an element of `Γ`. -/
def zG : Gam := RdG 0

theorem zG_coe : ((zG : Gam) : SO3) = z := rfl
theorem zG_sq : zG * zG = 1 := RdG_sq 0

/-- `aO` and `bD` are adjacent if they have a common element. -/
def cosetGraph : SimpleGraph CV where
  Adj x y := match x, y with
    | .inl a, .inr b => ∃ g : Gam, a = (g : Gam ⧸ OG) ∧ b = (g : Gam ⧸ DG)
    | .inr b, .inl a => ∃ g : Gam, a = (g : Gam ⧸ OG) ∧ b = (g : Gam ⧸ DG)
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

theorem adj_inl_inr {a : Gam ⧸ OG} {b : Gam ⧸ DG} :
    cosetGraph.Adj (.inl a) (.inr b) ↔ ∃ g : Gam, a = (g : Gam ⧸ OG) ∧ b = (g : Gam ⧸ DG) :=
  Iff.rfl

theorem not_adj_inl {a b : Gam ⧸ OG} : ¬ cosetGraph.Adj (.inl a) (.inl b) := id
theorem not_adj_inr {a b : Gam ⧸ DG} : ¬ cosetGraph.Adj (.inr a) (.inr b) := id

theorem mkO_eq {g h : Gam} :
    (g : Gam ⧸ OG) = (h : Gam ⧸ OG) ↔ ((g⁻¹ * h : Gam) : SO3) ∈ Octa := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]

theorem mkD_eq {g h : Gam} :
    (g : Gam ⧸ DG) = (h : Gam ⧸ DG) ↔ ((g⁻¹ * h : Gam) : SO3) ∈ Dih := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]

/-- The midpoint `gD` has exactly the neighbors `gO` and `gzO`. -/
theorem neighbors_mid (g : Gam) (a : Gam ⧸ OG) :
    cosetGraph.Adj (.inl a) (.inr (g : Gam ⧸ DG)) ↔
      a = (g : Gam ⧸ OG) ∨ a = ((g * zG : Gam) : Gam ⧸ OG) := by
  rw [adj_inl_inr]
  constructor
  · rintro ⟨h, rfl, hD⟩
    rw [mkD_eq] at hD
    rcases hD with hK | hK
    · left
      exact (mkO_eq.2 hK.1).symm
    · right
      refine (mkO_eq.2 ?_).symm
      have : ((g * zG)⁻¹ * h : Gam) = zG * (g⁻¹ * h) := by
        rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left zG_sq, mul_assoc]
      rw [this]
      exact hK.1
  · rintro (rfl | rfl)
    · exact ⟨g, rfl, rfl⟩
    · refine ⟨g * zG, rfl, mkD_eq.2 (Or.inr ?_)⟩
      have : g⁻¹ * (g * zG) = zG := by group
      rw [this, zG_coe, z_sq]
      exact K.one_mem

/-! ## Heights of vertices -/

theorem ht_mul_z_K (g k : Gam) (hk : (k : SO3) ∈ K) : ht (g * k * zG) = ht (g * zG) := by
  have : g * k * zG = g * zG * k := by
    rw [mul_assoc, mul_assoc]
    congr 1
    exact Subtype.ext (z_comm hk).symm
  rw [this]
  exact ht_mul_Octa _ _ hk.1

theorem ht_mid_wd (g d : Gam) (hd : (d : SO3) ∈ Dih) :
    ht (g * d) + ht (g * d * zG) = ht g + ht (g * zG) := by
  rcases hd with hk | hk
  · rw [ht_mul_Octa _ _ hk.1, ht_mul_z_K _ _ hk]
  · have hk' : ((zG * d : Gam) : SO3) ∈ K := hk
    have e : g * d = g * zG * (zG * d) := by
      rw [mul_assoc g, ← mul_assoc zG, zG_sq, one_mul]
    have h1 : ht (g * d) = ht (g * zG) := by rw [e]; exact ht_mul_Octa _ _ hk'.1
    have h2 : ht (g * d * zG) = ht g := by
      rw [e, ht_mul_z_K _ _ hk', mul_assoc, zG_sq, mul_one]
    rw [h1, h2, add_comm]

/-- Height of a vertex: `2 ht g` for `gO` and `ht g + ht (gz)` for `gD`. -/
noncomputable def vh : CV → ℕ
  | .inl a => Quotient.liftOn' a (fun g => 2 * ht g) (by
      intro g h hgh
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hgh
      have := ht_mul_Octa g (g⁻¹ * h) hgh
      rw [mul_inv_cancel_left] at this
      simp only [this])
  | .inr b => Quotient.liftOn' b (fun g => ht g + ht (g * zG)) (by
      intro g h hgh
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hgh
      have := ht_mid_wd g (g⁻¹ * h) hgh
      rw [mul_inv_cancel_left] at this
      exact this.symm)

theorem vh_old (g : Gam) : vh (.inl (g : Gam ⧸ OG)) = 2 * ht g := rfl
theorem vh_mid (g : Gam) : vh (.inr (g : Gam ⧸ DG)) = ht g + ht (g * zG) := rfl

theorem ht_z_cases (g : Gam) : ht (g * zG) = ht g + 1 ∨ ht g = ht (g * zG) + 1 := by
  have h1 := ht_mul_Rd_le g 0
  have h2 := ht_le_mul_Rd g 0
  have h3 := ht_mul_Rd_ne g 0
  change ht (g * zG) ≤ _ at h1
  change _ ≤ ht (g * zG) + 1 at h2
  change ht (g * zG) ≠ _ at h3
  omega

/-- Adjacent vertices have different heights. -/
theorem vh_ne : ∀ x y, cosetGraph.Adj x y → vh x ≠ vh y := by
  have key : ∀ g : Gam, vh (.inl (g : Gam ⧸ OG)) ≠ vh (.inr (g : Gam ⧸ DG)) := by
    intro g
    rw [vh_old, vh_mid]
    rcases ht_z_cases g with h | h <;> omega
  rintro (a | a) (b | b) h
  · exact absurd h not_adj_inl
  · obtain ⟨g, rfl, rfl⟩ := h; exact key g
  · obtain ⟨g, rfl, rfl⟩ := h; exact (key g).symm
  · exact absurd h not_adj_inr

/-! ## `O` permutes the four body diagonals transitively, with stabilizer `K` -/

theorem exists_conj (d : Fin 4) : ∃ h ∈ Octa, h * z = Rd d * h := by
  have H : ∀ d, ∃ M ∈ OList, M * rotM (diag 0) = rotM (diag d) * M := by decide +kernel
  obtain ⟨M, hM, h⟩ := H d
  exact ⟨⟨M, OList_valid M hM⟩, (mem_Octa_iff _).2 hM, Subtype.ext h⟩

theorem conj_exists (h : SO3) (hh : h ∈ Octa) : ∃ d, h * z = Rd d * h := by
  have H : ∀ M ∈ OList, ∃ d, M * rotM (diag 0) = rotM (diag d) * M := by decide +kernel
  obtain ⟨d, hd⟩ := H h.1 ((mem_Octa_iff _).1 hh)
  exact ⟨d, Subtype.ext hd⟩

theorem mem_K_of_comm (h : SO3) (hh : h ∈ Octa) (hc : h * z = z * h) : h ∈ K := by
  have H : ∀ M ∈ OList, M * rotM (diag 0) = rotM (diag 0) * M → M ∈ KList 0 := by
    decide +kernel
  exact (mem_Kline_iff _ _).2 (H h.1 ((mem_Octa_iff _).1 hh) (congrArg Subtype.val hc))

/-- If `hz = R_d h` with `h ∈ O`, then `ghz` and `gR_d` have the same height. -/
theorem ht_conj (g h : Gam) (hh : (h : SO3) ∈ Octa) (d : Fin 4)
    (hd : (h : SO3) * z = Rd d * h) : ht (g * h * zG) = ht (g * RdG d) := by
  have : g * h * zG = g * RdG d * h := by
    rw [mul_assoc, mul_assoc]
    congr 1
    exact Subtype.ext hd
  rw [this]
  exact ht_mul_Octa _ _ hh

/-! ## Lower neighbors -/

/-- The root. -/
def rootV : CV := .inl ((1 : Gam) : Gam ⧸ OG)
/-- The midpoint next to the root. -/
def midV : CV := .inr ((1 : Gam) : Gam ⧸ DG)

/-- Every vertex other than the root has a lower neighbor. -/
theorem exists_lower (v : CV) (hv : v ≠ rootV) : ∃ u, cosetGraph.Adj v u ∧ vh u < vh v := by
  rcases v with a | b
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    rcases hk : ht g with _ | k
    · exfalso
      apply hv
      rw [ht_eq_zero_iff] at hk
      refine congrArg Sum.inl (mkO_eq.2 ?_)
      simpa using Octa.inv_mem hk
    · obtain ⟨d, hd, -⟩ := height_claim g k hk
      obtain ⟨h, hh, hc⟩ := exists_conj d
      let h' : Gam := ⟨h, Octa_le_Gam hh⟩
      refine ⟨.inr ((g * h' : Gam) : Gam ⧸ DG), ⟨g * h', mkO_eq.2 ?_, rfl⟩, ?_⟩
      · rw [inv_mul_cancel_left]; exact hh
      · change vh (.inr ((g * h' : Gam) : Gam ⧸ DG)) < vh (.inl (g : Gam ⧸ OG))
        rw [vh_mid, vh_old, ht_mul_Octa g h' hh, ht_conj g h' hh d hc, hd, hk]
        omega
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    change ∃ u, cosetGraph.Adj (.inr (g : Gam ⧸ DG)) u ∧ vh u < vh (.inr (g : Gam ⧸ DG))
    rcases ht_z_cases g with h | h
    · refine ⟨.inl (g : Gam ⧸ OG), ((neighbors_mid g _).2 (Or.inl rfl)).symm, ?_⟩
      rw [vh_mid, vh_old]; omega
    · refine ⟨.inl ((g * zG : Gam) : Gam ⧸ OG), ((neighbors_mid g _).2 (Or.inr rfl)).symm, ?_⟩
      rw [vh_mid, vh_old]; omega

/-- A vertex has at most one lower neighbor. -/
theorem lower_unique (v u u' : CV) (hu : cosetGraph.Adj v u) (hu' : cosetGraph.Adj v u')
    (h : vh u < vh v) (h' : vh u' < vh v) : u = u' := by
  rcases v with a | b
  · rcases u with u | b
    · exact absurd hu not_adj_inl
    rcases u' with u' | b'
    · exact absurd hu' not_adj_inl
    obtain ⟨g₁, h1, rfl⟩ := hu
    obtain ⟨g₂, h2, rfl⟩ := hu'
    subst h1
    -- `g₂ = g₁ h` with `h ∈ O`; both `g₁ z` and `g₂ z` are lower than `g₁`
    have hO := mkO_eq.1 h2
    have e2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
    generalize g₁⁻¹ * g₂ = t at hO e2
    subst e2
    have hz1 : ht (g₁ * zG) < ht g₁ := by rw [vh_mid, vh_old] at h; omega
    have hz2 : ht (g₁ * t * zG) < ht g₁ := by
      rw [vh_mid, vh_old, ht_mul_Octa g₁ t hO] at h'; omega
    obtain ⟨d, hd⟩ := conj_exists t hO
    rw [ht_conj g₁ t hO d hd] at hz2
    obtain ⟨k, hk⟩ : ∃ k, ht g₁ = k + 1 := ⟨ht g₁ - 1, by omega⟩
    obtain ⟨d₀, -, hother⟩ := height_claim g₁ k hk
    have e0 : (0 : Fin 4) = d₀ := by
      by_contra hne
      have := hother 0 hne
      change ht (g₁ * zG) = _ at this
      omega
    have ed : d = d₀ := by
      by_contra hne
      have := hother d hne
      omega
    have hK : (t : SO3) ∈ K := mem_K_of_comm _ hO (by rw [hd, ed, ← e0]; rfl)
    refine congrArg Sum.inr (mkD_eq.2 (Or.inl ?_))
    rw [inv_mul_cancel_left]; exact hK
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    rcases u with a | u
    swap
    · exact absurd hu not_adj_inr
    rcases u' with a' | u'
    swap
    · exact absurd hu' not_adj_inr
    change vh _ < vh (.inr (g : Gam ⧸ DG)) at h
    change vh _ < vh (.inr (g : Gam ⧸ DG)) at h'
    rcases (neighbors_mid g a).1 hu.symm with rfl | rfl <;>
      rcases (neighbors_mid g a').1 hu'.symm with rfl | rfl
    · rfl
    · exfalso; rw [vh_mid, vh_old] at h h'; omega
    · exfalso; rw [vh_mid, vh_old] at h h'; omega
    · rfl

/-- **The coset graph is a tree.** -/
theorem cosetGraph_isTree : cosetGraph.IsTree :=
  isTree_of_height vh rootV vh_ne exists_lower lower_unique

/-! ## All fields of `ArithmeticTree` -/

/-- Old vertices are the cosets of `O`. -/
def oldV : CV → Prop
  | .inl _ => True
  | .inr _ => False

theorem smul_mkO (g h : Gam) : g • (.inl (h : Gam ⧸ OG) : CV) = .inl ((g * h : Gam) : Gam ⧸ OG) :=
  rfl
theorem smul_mkD (g h : Gam) : g • (.inr (h : Gam ⧸ DG) : CV) = .inr ((g * h : Gam) : Gam ⧸ DG) :=
  rfl

/-- **The coset tree satisfies all hypotheses of R1.** -/
theorem arithmeticTree_coset : ArithmeticTree cosetGraph oldV rootV midV where
  tree := cosetGraph_isTree
  acts := by
    rintro g (a | a) (b | b) h
    · exact absurd h not_adj_inl
    · obtain ⟨t, rfl, rfl⟩ := h
      exact ⟨g * t, rfl, rfl⟩
    · obtain ⟨t, rfl, rfl⟩ := h
      exact ⟨g * t, rfl, rfl⟩
    · exact absurd h not_adj_inr
  pres := by rintro g (a | a) <;> exact Iff.rfl
  root_old := trivial
  kinds := by
    rintro (a | a) (b | b) h
    · exact absurd h not_adj_inl
    · simp [oldV]
    · simp [oldV]
    · exact absurd h not_adj_inr
  two := by
    rintro (w | w) hw y₁ y₂ y₃ h₁ h₂ h₃
    · exact absurd trivial hw
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    rcases y₁ with a₁ | a₁
    swap
    · exact absurd h₁ not_adj_inr
    rcases y₂ with a₂ | a₂
    swap
    · exact absurd h₂ not_adj_inr
    rcases y₃ with a₃ | a₃
    swap
    · exact absurd h₃ not_adj_inr
    rcases (neighbors_mid g a₁).1 h₁.symm with rfl | rfl <;>
      rcases (neighbors_mid g a₂).1 h₂.symm with rfl | rfl <;>
      rcases (neighbors_mid g a₃).1 h₃.symm with rfl | rfl <;> simp
  stab_root := by
    ext g
    rw [MulAction.mem_stabilizer_iff, rootV, smul_mkO, Sum.inl.injEq, eq_comm, mkO_eq,
      Subgroup.mem_subgroupOf]
    simp
  stab_mid := by
    ext g
    rw [MulAction.mem_stabilizer_iff, midV, smul_mkD, Sum.inr.injEq, eq_comm, mkD_eq,
      Subgroup.mem_subgroupOf]
    simp
  flag := by
    rintro (y | y) (w | w) hy h
    · exact absurd h not_adj_inl
    · obtain ⟨g, rfl, rfl⟩ := h
      exact ⟨g, by rw [rootV, smul_mkO, mul_one], by rw [midV, smul_mkD, mul_one]⟩
    · exact absurd hy id
    · exact absurd hy id

/-! ## Supplement: the graph before subdivision and the edge group

These statements complete the comparison with the manuscript.  The proof of T1 does not use
them. -/

/-- The four cosets `g R_ℓ O` are pairwise different. -/
theorem neighbors_distinct (g : Gam) (d d' : Fin 4)
    (h : ((g * RdG d : Gam) : Gam ⧸ OG) = ((g * RdG d' : Gam) : Gam ⧸ OG)) : d = d' := by
  have H : ∀ d d', rotM (diag d) * rotM (diag d') ∈ OList → d = d' := by decide +kernel
  apply H
  have h1 := mkO_eq.1 h
  have e : (g * RdG d)⁻¹ * (g * RdG d') = RdG d * RdG d' := by
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left (RdG_sq d)]; group
  rw [e, mem_Octa_iff] at h1
  exact h1

/-- Two old vertices have a common midpoint and are different if and only if the second one is
`g R_ℓ O` for a body diagonal `ℓ`. -/
theorem old_neighbors_iff (g : Gam) (a : Gam ⧸ OG) :
    (a ≠ (g : Gam ⧸ OG) ∧ ∃ b, cosetGraph.Adj (.inl (g : Gam ⧸ OG)) (.inr b) ∧
      cosetGraph.Adj (.inl a) (.inr b)) ↔ ∃ d, a = ((g * RdG d : Gam) : Gam ⧸ OG) := by
  have step : ∀ t : Gam, (t : SO3) ∈ Octa →
      ∃ d, ((g * t * zG : Gam) : Gam ⧸ OG) = ((g * RdG d : Gam) : Gam ⧸ OG) := by
    intro t ht'
    obtain ⟨d, hd⟩ := conj_exists t ht'
    refine ⟨d, (mkO_eq.2 ?_).symm⟩
    have e : g * t * zG = g * RdG d * t := by
      rw [mul_assoc, mul_assoc]
      congr 1
      exact Subtype.ext hd
    rw [e, inv_mul_cancel_left]
    exact ht'
  constructor
  · rintro ⟨hne, b, h1, h2⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    rcases (neighbors_mid h _).1 h1 with e1 | e1 <;> rcases (neighbors_mid h a).1 h2 with e2 | e2
    · exact absurd (e2.trans e1.symm) hne
    · obtain ⟨d, hd⟩ := step (g⁻¹ * h) (mkO_eq.1 e1)
      exact ⟨d, by rw [e2, ← hd, mul_inv_cancel_left]⟩
    · obtain ⟨d, hd⟩ := step (g⁻¹ * (h * zG)) (mkO_eq.1 e1)
      refine ⟨d, ?_⟩
      rw [e2, ← hd, mul_inv_cancel_left, mul_assoc, zG_sq, mul_one]
    · exact absurd (e2.trans e1.symm) hne
  · rintro ⟨d, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := mkO_eq.1 h.symm
      rw [inv_mul_cancel_left] at h1
      exact Rd_not_mem_Octa d h1
    · obtain ⟨h, hh, hc⟩ := exists_conj d
      let h' : Gam := ⟨h, Octa_le_Gam hh⟩
      refine ⟨((g * h' : Gam) : Gam ⧸ DG), (neighbors_mid _ _).2 (Or.inl (mkO_eq.2 ?_)),
        (neighbors_mid _ _).2 (Or.inr (mkO_eq.2 ?_))⟩
      · rw [inv_mul_cancel_left]; exact hh
      · have e : g * h' * zG = g * RdG d * h' := by
          rw [mul_assoc, mul_assoc]
          congr 1
          exact Subtype.ext hc
        rw [e, inv_mul_cancel_left]; exact hh

/-- The stabilizer of the edge between the root and `midV` is `K`. -/
theorem edgeGroup_root : edgeGroup Gam rootV midV = K.subgroupOf Gam := by
  ext g
  rw [Subgroup.mem_inf, arithmeticTree_coset.stab_root, arithmeticTree_coset.stab_mid,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    ← Subgroup.mem_inf, Octa_inf_Dih]

end KSProbe
