module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
/-
PHYSICS-NOGO-C01-LEAN-001 R1 — P2: global consistency on a tree.

Part A is about an arbitrary group `G` acting on an arbitrary tree.  The local extension
properties (E1)–(E3) are HYPOTHESES there.
Part B specialises to `Γ = SO₃(ℤ[1/6])` and replaces (E1)–(E3) by the lemmas proved in the
LOCAL file.  The existence of the tree with the required action is still a HYPOTHESIS
(`ArithmeticTree`).  T1 IS NOT PROVED IN THIS PROJECT.
-/
public import PHYSICS_NOGO_C01_LEAN_R1_LOCAL
@[expose] public section


open SimpleGraph

namespace KSProbe

/-! # Part A: rooted trees -/

section RootedTree
variable {V : Type*} {T : SimpleGraph V}

/-- In a tree, a neighbor of `v` that is closer to the root is unique. -/
theorem parent_unique (hT : T.IsTree) (x₀ : V) {v u u' : V} (hu : T.Adj v u) (hu' : T.Adj v u')
    (h : T.dist x₀ u < T.dist x₀ v) (h' : T.dist x₀ u' < T.dist x₀ v) : u = u' := by
  classical
  have key : ∀ {w}, T.Adj v w → T.dist x₀ w < T.dist x₀ v →
      ∃ p : T.Walk v x₀, p.IsPath ∧ p.snd = w := by
    intro w hw hlt
    obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist w x₀
    refine ⟨Walk.cons hw p, ?_, by simp⟩
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, fun hmem => ?_⟩
    have h1 : T.dist v x₀ ≤ p.length :=
      (SimpleGraph.dist_le (p.dropUntil v hmem)).trans (p.length_dropUntil_le_length hmem)
    rw [hpl, dist_comm (u := v), dist_comm (u := w)] at h1
    omega
  obtain ⟨p, hp, rfl⟩ := key hu h
  obtain ⟨q, hq, rfl⟩ := key hu' h'
  rw [(hT.existsUnique_path v x₀).unique hp hq]

/-- Every vertex other than the root has a neighbor that is one step closer. -/
theorem exists_parent (hT : T.IsTree) (x₀ : V) {v : V} (hv : v ≠ x₀) :
    ∃ u, T.Adj v u ∧ T.dist x₀ v = T.dist x₀ u + 1 := by
  obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist v x₀
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ u _ h q =>
    refine ⟨u, h, ?_⟩
    have h1 : T.dist u x₀ ≤ q.length := SimpleGraph.dist_le q
    rw [Walk.length_cons, dist_comm] at hpl
    rw [dist_comm] at h1
    rcases hT.dist_eq_dist_add_one_of_adj x₀ h with h2 | h2 <;> omega

open Classical in
/-- The parent `p(v)` of a vertex; by convention the root is its own parent. -/
noncomputable def parent (hT : T.IsTree) (x₀ v : V) : V :=
  if h : v ≠ x₀ then (exists_parent hT x₀ h).choose else x₀

theorem adj_parent (hT : T.IsTree) (x₀ : V) {v : V} (hv : v ≠ x₀) :
    T.Adj v (parent hT x₀ v) := by
  rw [parent, dif_pos hv]; exact (exists_parent hT x₀ hv).choose_spec.1

theorem dist_parent (hT : T.IsTree) (x₀ : V) {v : V} (hv : v ≠ x₀) :
    T.dist x₀ v = T.dist x₀ (parent hT x₀ v) + 1 := by
  rw [parent, dif_pos hv]; exact (exists_parent hT x₀ hv).choose_spec.2

/-- If a path starts with a step away from the root, every later vertex is farther from the
root than the start. -/
theorem dist_lt_of_first_step_up (hT : T.IsTree) (x₀ : V) :
    ∀ {v u x : V} (h : T.Adj v u) (q : T.Walk u x), (Walk.cons h q).IsPath →
      T.dist x₀ v < T.dist x₀ u → T.dist x₀ v < T.dist x₀ x := by
  intro v u x h q
  induction q generalizing v with
  | nil => exact fun _ h => h
  | @cons u w x h' q ih =>
    intro hp hlt
    have hp' := (Walk.cons_isPath_iff _ _).1 hp
    have hvw : v ≠ w := by
      rintro rfl
      exact hp'.2 (by simp)
    have huw : T.dist x₀ u < T.dist x₀ w := by
      rcases hT.dist_eq_dist_add_one_of_adj x₀ h' with h2 | h2
      · exact absurd (parent_unique hT x₀ h.symm h' hlt (by omega)) hvw
      · omega
    exact hlt.trans (ih h' hp'.1 huw)

/-- If `x ≠ v` is not farther from the root than `v`, the path from `v` to `x` starts with the
parent of `v`. -/
theorem parent_mem_path (hT : T.IsTree) (x₀ : V) {v x : V} (hx : x ≠ v)
    (hd : T.dist x₀ x ≤ T.dist x₀ v) (p : T.Walk v x) (hp : p.IsPath) :
    parent hT x₀ v ∈ p.support := by
  cases p with
  | nil => exact absurd rfl hx
  | @cons _ u _ h q =>
    have hlt : T.dist x₀ u < T.dist x₀ v := by
      by_contra hcon
      have hup : T.dist x₀ v < T.dist x₀ u := by
        rcases hT.dist_eq_dist_add_one_of_adj x₀ h with h2 | h2 <;> omega
      have := dist_lt_of_first_step_up hT x₀ h q hp hup
      omega
    have hv : v ≠ x₀ := by
      rintro rfl
      simp at hlt
    have : parent hT x₀ v = u :=
      parent_unique hT x₀ (adj_parent hT x₀ hv) h (by have := dist_parent hT x₀ hv; omega) hlt
    rw [this]
    simp

/-- Breadth-first order: vertices are listed by nondecreasing distance from the root. -/
structure IsBFSOrder (T : SimpleGraph V) (x₀ : V) (y : ℕ → V) : Prop where
  bij : Function.Bijective y
  zero : y 0 = x₀
  mono : ∀ i j, i ≤ j → T.dist x₀ (y i) ≤ T.dist x₀ (y j)

end RootedTree

/-! # Part A: group actions -/

section Action
variable {G : Type*} [Group G] {V : Type*} [MulAction G V] {T : SimpleGraph V}

/-- `G` acts on the graph `T` by automorphisms. -/
def ActsOn (G : Type*) [Group G] {V : Type*} [MulAction G V] (T : SimpleGraph V) : Prop :=
  ∀ (g : G) (x y : V), T.Adj x y → T.Adj (g • x) (g • y)

/-- **Lemma 3.8.** If `g` fixes two vertices of a tree, it fixes the path between them. -/
theorem lemma_3_8 (hT : T.IsTree) (hact : ActsOn G T) {g : G} {x y : V} (hx : g • x = x)
    (hy : g • y = y) (p : T.Walk x y) (hp : p.IsPath) : ∀ v ∈ p.support, g • v = v := by
  let φ : T →g T := ⟨fun v => g • v, fun {a b} h => hact g a b h⟩
  have hφ : Function.Injective φ := MulAction.injective g
  have h1 : (p.map φ).IsPath := Walk.map_isPath_of_injective hφ hp
  have h2 : ((p.map φ).copy hx hy).IsPath := by simpa using h1
  have h3 : (p.map φ).copy hx hy = p := (hT.existsUnique_path x y).unique h2 hp
  have h4 : p.support.map φ = p.support := by
    have := congrArg Walk.support h3
    simpa using this
  have h5 : p.support.map φ = p.support.map id := by rw [h4, List.map_id]
  exact fun v hv => List.map_inj_left.1 h5 v hv

/-- **Lemma 5.2 (★).** If `v ≠ x`, `x` is not farther from the root than `v`, and `r` fixes
both, then `r` fixes the parent of `v`. -/
theorem lemma_5_2 (hT : T.IsTree) (hact : ActsOn G T) (x₀ : V) {r : G} {x v : V} (hxv : x ≠ v)
    (hd : T.dist x₀ x ≤ T.dist x₀ v) (hx : r • x = x) (hv : r • v = v) :
    r • parent hT x₀ v = parent hT x₀ v := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path v x
  exact lemma_3_8 hT hact hv hx p hp _ (parent_mem_path hT x₀ hxv hd p hp)

/-- Lemma 5.2 (★) as stated in the manuscript, for a breadth-first list `y₀, y₁, …`. -/
theorem lemma_5_2_bfs (hT : T.IsTree) (hact : ActsOn G T) (x₀ : V) {y : ℕ → V}
    (hy : IsBFSOrder T x₀ y) {i n : ℕ} (hin : i < n) {r : G}
    (hr : r ∈ MulAction.stabilizer G (y i) ⊓ MulAction.stabilizer G (y n)) :
    r ∈ MulAction.stabilizer G (parent hT x₀ (y n)) ⊓ MulAction.stabilizer G (y n) :=
  ⟨lemma_5_2 hT hact x₀ (fun h => hin.ne (hy.bij.1 h)) (hy.mono _ _ hin.le) hr.1 hr.2, hr.2⟩

/-- The edge group `G_v ∩ G_w`. -/
abbrev edgeGroup (G : Type*) [Group G] {V : Type*} [MulAction G V] (v w : V) : Subgroup G :=
  MulAction.stabilizer G v ⊓ MulAction.stabilizer G w

/-- `f` takes the value `1` on every involution of `H`. -/
def AllOne (H : Subgroup G) (f : G → Bool) : Prop := ∀ r ∈ H, IsInvol r → f r = true

/-- `f` and `f'` agree on the involutions of `H`. -/
def AgreeOn (H : Subgroup G) (f f' : G → Bool) : Prop := ∀ r ∈ H, IsInvol r → f r = f' r

/-- Hypotheses of the abstract theorem: a tree with two kinds of vertices (`old y` or
midpoint) and the local extension properties (E1)–(E3) at every edge. -/
structure LocalData (G : Type*) [Group G] {V : Type*} [MulAction G V] (T : SimpleGraph V)
    (old : V → Prop) (x₀ : V) : Prop where
  tree : T.IsTree
  acts : ActsOn G T
  root_old : old x₀
  kinds : ∀ x y, T.Adj x y → (old x ↔ ¬ old y)
  /-- A midpoint has at most two neighbors. -/
  two : ∀ w, ¬ old w → ∀ y₁ y₂ y₃, T.Adj w y₁ → T.Adj w y₂ → T.Adj w y₃ →
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃
  /-- The stabilizer of the root has a KS coloring. -/
  root_ks : ∃ f, IsKS (MulAction.stabilizer G x₀) f
  /-- (E1) -/
  E1 : ∀ y w, old y → T.Adj y w → ∀ f, IsKS (MulAction.stabilizer G y) f →
    ¬ AllOne (edgeGroup G y w) f
  /-- (E2) -/
  E2 : ∀ y w, old y → T.Adj y w → ∀ f₀ : G → Bool, ¬ AllOne (edgeGroup G y w) f₀ →
    ∃ f, IsKS (MulAction.stabilizer G y) f ∧ AgreeOn (edgeGroup G y w) f f₀
  /-- (E3) -/
  E3 : ∀ y w, old y → T.Adj y w → ∀ f₀ : G → Bool,
    ∃ f, IsKS (MulAction.stabilizer G w) f ∧ AgreeOn (edgeGroup G y w) f f₀

variable {old : V → Prop} {x₀ : V}

/-- Lemma 4.5(b), first part: the edge groups at a midpoint coincide.  Derived from the fact
that a midpoint has at most two neighbors. -/
theorem edgeGroup_eq (D : LocalData G T old x₀) {w y y' : V} (hw : ¬ old w)
    (hy : T.Adj w y) (hy' : T.Adj w y') : edgeGroup G y w = edgeGroup G y' w := by
  have key : ∀ {y y'}, T.Adj w y → T.Adj w y' → edgeGroup G y w ≤ edgeGroup G y' w := by
    rintro y y' hy hy' g ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h1' : g • y = y := h1
    have h2' : g • w = w := h2
    change g • y' = y'
    have h3 : T.Adj w (g • y') := by
      have := D.acts g w y' hy'
      rwa [h2'] at this
    rcases D.two w hw y y' (g • y') hy hy' h3 with h | h | h
    · rw [← h, h1']
    · have : y = y' := MulAction.injective g (h1'.trans h)
      rw [← this, h1']
    · exact h.symm
  exact le_antisymm (key hy hy') (key hy' hy)

/-- **Proposition 5.3, tree form.**  There are KS colorings `F v` of all vertex stabilizers
such that (A) `F x` and `F y` agree on every involution that fixes `x` and `y`, and
(B) for a midpoint `w`, `F w` is not constantly `1` on the edge group to the parent.
The recursion is on the distance from the root, so no enumeration of `V` and no local
finiteness is needed. -/
theorem prop_5_3 (D : LocalData G T old x₀) :
    ∃ F : V → G → Bool,
      (∀ v, IsKS (MulAction.stabilizer G v) (F v)) ∧
      (∀ x y, AgreeOn (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) (F x) (F y)) ∧
      (∀ w, ¬ old w → ¬ AllOne (edgeGroup G (parent D.tree x₀ w) w) (F w)) := by
  classical
  have hT := D.tree
  obtain ⟨fr, hfr⟩ := D.root_ks
  -- the extension from the parent, whenever it exists
  let ext : V → (G → Bool) → (G → Bool) := fun v f₀ =>
    if h : ∃ f, IsKS (MulAction.stabilizer G v) f ∧
        AgreeOn (edgeGroup G (parent hT x₀ v) v) f f₀ then h.choose else f₀
  -- recursion on the distance from the root
  let F' : ℕ → V → G → Bool := fun n => Nat.rec (fun _ => fr)
    (fun _ f v => ext v (f (parent hT x₀ v))) n
  let F : V → G → Bool := fun v => F' (T.dist x₀ v) v
  have hF0 : F x₀ = fr := by simp [F, F']
  have hFs : ∀ v, v ≠ x₀ → F v = ext v (F (parent hT x₀ v)) := by
    intro v hv
    simp only [F, F']
    rw [dist_parent hT x₀ hv]
  have hspec : ∀ v, (∃ f, IsKS (MulAction.stabilizer G v) f ∧
      AgreeOn (edgeGroup G (parent hT x₀ v) v) f (F (parent hT x₀ v))) → v ≠ x₀ →
      IsKS (MulAction.stabilizer G v) (F v) ∧
      AgreeOn (edgeGroup G (parent hT x₀ v) v) (F v) (F (parent hT x₀ v)) := by
    intro v h hv
    rw [hFs v hv]
    simp only [ext]
    rw [dif_pos h]
    exact h.choose_spec
  -- the main induction
  have main : ∀ n, ∀ v, T.dist x₀ v = n →
      IsKS (MulAction.stabilizer G v) (F v) ∧
      (v ≠ x₀ → AgreeOn (edgeGroup G (parent hT x₀ v) v) (F v) (F (parent hT x₀ v))) ∧
      (¬ old v → ¬ AllOne (edgeGroup G (parent hT x₀ v) v) (F v)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hvn
      by_cases hv : v = x₀
      · subst hv
        exact ⟨by rw [hF0]; exact hfr, fun h => absurd rfl h, fun h => absurd D.root_old h⟩
      · have hadj := adj_parent hT x₀ hv
        have hdist := dist_parent hT x₀ hv
        obtain ⟨ih1, -, ih3⟩ := ih _ (by omega) (parent hT x₀ v) rfl
        by_cases hold : old v
        · -- Case 2: `v` is an old vertex, its parent `w` is a midpoint
          have hw : ¬ old (parent hT x₀ v) := (D.kinds _ _ hadj).1 hold
          have hw0 : parent hT x₀ v ≠ x₀ := fun h => hw (by rw [h]; exact D.root_old)
          have hB := ih3 hw
          have hadj' := adj_parent hT x₀ hw0
          have heq : edgeGroup G (parent hT x₀ (parent hT x₀ v)) (parent hT x₀ v) =
              edgeGroup G v (parent hT x₀ v) := edgeGroup_eq D hw hadj' hadj.symm
          rw [heq] at hB
          obtain ⟨f, hf, hag⟩ := D.E2 v _ hold hadj _ hB
          have hag' : AgreeOn (edgeGroup G (parent hT x₀ v) v) f (F (parent hT x₀ v)) :=
            fun r hr => hag r ⟨hr.2, hr.1⟩
          have := hspec v ⟨f, hf, hag'⟩ hv
          exact ⟨this.1, fun _ => this.2, fun h => absurd hold h⟩
        · -- Case 1: `v` is a midpoint, its parent `w` is an old vertex
          have hw : old (parent hT x₀ v) := by
            by_contra h
            exact hold ((D.kinds _ _ hadj).2 h)
          have hE1 := D.E1 _ v hw hadj.symm _ ih1
          have := hspec v (D.E3 _ v hw hadj.symm _) hv
          refine ⟨this.1, fun _ => this.2, fun _ hall => hE1 fun r hr hri => ?_⟩
          rw [← this.2 r hr hri]
          exact hall r hr hri
  refine ⟨F, fun v => (main _ v rfl).1, ?_, fun w hw => (main _ w rfl).2.2 hw⟩
  -- (A): by (★) and induction on the sum of the distances
  have hA : ∀ n x y, T.dist x₀ x + T.dist x₀ y = n → T.dist x₀ x ≤ T.dist x₀ y →
      AgreeOn (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y) (F x) (F y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn hle r hr hri
      by_cases hxy : x = y
      · rw [hxy]
      · have hy0 : y ≠ x₀ := by
          rintro rfl
          rw [SimpleGraph.dist_self, Nat.le_zero] at hle
          exact hxy ((hT.connected.dist_eq_zero_iff.1 hle).symm)
        have hstar := lemma_5_2 hT D.acts x₀ hxy hle hr.1 hr.2
        have hdist := dist_parent hT x₀ hy0
        have e1 : F y r = F (parent hT x₀ y) r :=
          (main _ y rfl).2.1 hy0 r ⟨hstar, hr.2⟩ hri
        rw [e1]
        rcases le_total (T.dist x₀ x) (T.dist x₀ (parent hT x₀ y)) with h | h
        · exact ih _ (by omega) x _ rfl h r ⟨hr.1, hstar⟩ hri
        · exact (ih _ (by omega) _ x rfl h r ⟨hstar, hr.1⟩ hri).symm
  intro x y r hr hri
  rcases le_total (T.dist x₀ x) (T.dist x₀ y) with h | h
  · exact hA _ x y rfl h r hr hri
  · exact (hA _ y x rfl h r ⟨hr.2, hr.1⟩ hri).symm

/-- Proposition 5.3 as stated in the manuscript, for a breadth-first list of the vertices. -/
theorem prop_5_3_bfs (D : LocalData G T old x₀) {y : ℕ → V} (_hy : IsBFSOrder T x₀ y) :
    ∃ f : ℕ → G → Bool,
      (∀ n, IsKS (MulAction.stabilizer G (y n)) (f n)) ∧
      (∀ i n r, r ∈ MulAction.stabilizer G (y i) ⊓ MulAction.stabilizer G (y n) → IsInvol r →
        f i r = f n r) ∧
      (∀ n, ¬ old (y n) → ¬ AllOne (edgeGroup G (parent D.tree x₀ (y n)) (y n)) (f n)) := by
  obtain ⟨F, h1, h2, h3⟩ := prop_5_3 D
  exact ⟨fun n => F (y n), fun n => h1 _, fun i n r hr hri => h2 _ _ r hr hri,
    fun n => h3 _⟩

/-- **Section 6, abstract form.**  If moreover every Klein four-subgroup of `G` fixes a vertex,
then the whole group has a KS coloring.  (The hypothesis `hfix` is Corollary 3.10.) -/
theorem global_coloring (D : LocalData G T old x₀)
    (hfix : ∀ W : Subgroup G, IsKleinFour W → ∃ v : V, W ≤ MulAction.stabilizer G v) :
    ∃ f, IsKS (⊤ : Subgroup G) f := by
  classical
  obtain ⟨F, h1, h2, -⟩ := prop_5_3 D
  let f : G → Bool := fun r => if h : ∃ v : V, r • v = v then F h.choose r else false
  have hf : ∀ r v, IsInvol r → r • v = v → f r = F v r := by
    intro r v hri hv
    have h : ∃ v : V, r • v = v := ⟨v, hv⟩
    simp only [f, dif_pos h]
    exact h2 _ _ r ⟨h.choose_spec, hv⟩ hri
  refine ⟨f, (isKS_iff_kleinFour _ _).2 fun W _ hW => ?_⟩
  obtain ⟨v, hv⟩ := hfix W hW
  obtain ⟨r, ⟨hrW, hr1, hfr⟩, huniq⟩ := (isKS_iff_kleinFour _ _).1 (h1 v) W hv hW
  have hinv : ∀ x ∈ W, x ≠ 1 → IsInvol x := fun x hx h1 =>
    ⟨h1, congrArg Subtype.val (IsKleinFour.mul_self (⟨x, hx⟩ : W))⟩
  refine ⟨r, ⟨hrW, hr1, ?_⟩, fun x ⟨hx, hx1, hfx⟩ => huniq x ⟨hx, hx1, ?_⟩⟩
  · rw [hf r v (hinv r hrW hr1) (hv hrW)]; exact hfr
  · rw [hf x v (hinv x hx hx1) (hv hx)] at hfx; exact hfx

/-! ## Klein four-subgroups have fixed vertices

This is Corollary 3.10 for Klein four-subgroups.  The manuscript proves it for all finite
subgroups by removing leaves (Lemma 3.9).  Here the midpoint of the path from `x` to `s • x`
is used instead; only Klein four-subgroups are covered, which is all that `IsKS` needs. -/

/-- Along a walk the kind of vertex changes at each step. -/
theorem kind_iff_even (hk : ∀ x y, T.Adj x y → (old x ↔ ¬ old y)) {x y : V} (p : T.Walk x y) :
    (old x ↔ old y) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [Walk.length_cons, Nat.even_add_one, ← ih, hk _ _ h]
    tauto

/-- If `s` has order two and preserves the kinds, the middle vertex of the path from `x` to
`s • x` is fixed by `s`. -/
theorem exists_fixed_on_path (hT : T.IsTree) (hact : ActsOn G T)
    (hk : ∀ x y, T.Adj x y → (old x ↔ ¬ old y)) (hpres : ∀ (g : G) x, old (g • x) ↔ old x)
    {s : G} (hs : s * s = 1) {x : V} (p : T.Walk x (s • x)) (hp : p.IsPath) :
    ∃ v ∈ p.support, s • v = v := by
  let φ : T →g T := ⟨fun v => s • v, fun {a b} h => hact s a b h⟩
  have hφ : Function.Injective φ := MulAction.injective s
  have hss : s • s • x = x := by rw [smul_smul, hs, one_smul]
  have h1 : (p.map φ).IsPath := Walk.map_isPath_of_injective hφ hp
  have h1' : ((p.map φ).copy rfl hss).IsPath := by simpa using h1
  have h2 : ((p.map φ).copy rfl hss).reverse.IsPath := h1'.reverse
  have h3 : ((p.map φ).copy rfl hss).reverse = p := (hT.existsUnique_path _ _).unique h2 hp
  have heven : Even p.length := (kind_iff_even hk p).1 (hpres s x).symm
  obtain ⟨n, hn⟩ := heven
  refine ⟨p.getVert n, p.getVert_mem_support n, ?_⟩
  have h4 : ((p.map φ).copy rfl hss).reverse.getVert n = p.getVert n := by rw [h3]
  rw [Walk.getVert_reverse, Walk.length_copy, Walk.length_map, Walk.getVert_copy,
    Walk.getVert_map, hn, Nat.add_sub_cancel] at h4
  exact h4

theorem kleinFour_fixes_vertex (hT : T.IsTree) (hact : ActsOn G T)
    (hk : ∀ x y, T.Adj x y → (old x ↔ ¬ old y)) (hpres : ∀ (g : G) x, old (g • x) ↔ old x)
    (W : Subgroup G) (hW : IsKleinFour W) : ∃ v : V, W ≤ MulAction.stabilizer G v := by
  have hsq : ∀ x ∈ W, x * x = 1 := fun x hx =>
    congrArg Subtype.val (IsKleinFour.mul_self (⟨x, hx⟩ : W))
  -- three elements 1, r, s generate W
  have hcard : Nat.card W = 4 := hW.card_four
  have hfin : Finite W := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype W := Fintype.ofFinite W
  have hcard' : Fintype.card W = 4 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  classical
  obtain ⟨r, hr1⟩ : ∃ r : W, r ≠ 1 := Fintype.exists_ne_of_one_lt_card (by omega) 1
  obtain ⟨s, hs⟩ : ∃ s : W, s ∉ ({1, r} : Finset W) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset W) ⊆ {1, r} := fun x _ => hcon x
    have := (Finset.card_le_card h1).trans Finset.card_le_two
    simp [hcard'] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hall : ∀ x : W, x = 1 ∨ x = r ∨ x = s ∨ x = r * s := by
    have h4 : ({1, r, s, r * s} : Finset W) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard']
      have a0 : r * s ≠ 1 := fun h => hs.2 (by
        have h2 := IsKleinFour.mul_self r
        exact (mul_left_cancel (h2.trans h.symm)).symm)
      have a1 : r ≠ r * s := fun h => hs.1 (by simpa using h.symm)
      have a2 : s ≠ r * s := fun h => hr1 (by simpa using h.symm)
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hr1, Ne.symm hs.1, a0.symm]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hs.2, a1]),
        Finset.card_insert_of_notMem (by simp [a2]), Finset.card_singleton]
    intro x
    have := Finset.mem_univ x
    rw [← h4] at this
    simpa using this
  have hcomm : (r : G) * s = s * r :=
    comm_of_sq (hsq _ r.2) (hsq _ s.2) (hsq _ (W.mul_mem r.2 s.2))
  obtain ⟨x₁⟩ := hT.connected.nonempty
  -- a vertex fixed by r
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path x₁ ((r : G) • x₁)
  obtain ⟨x, -, hx⟩ := exists_fixed_on_path hT hact hk hpres (hsq _ r.2) p hp
  -- the path from x to s • x is fixed by r
  have hsx : (r : G) • (s : G) • x = (s : G) • x := by
    rw [smul_smul, hcomm, ← smul_smul, hx]
  obtain ⟨q, hq, -⟩ := hT.existsUnique_path x ((s : G) • x)
  obtain ⟨v, hv, hsv⟩ := exists_fixed_on_path hT hact hk hpres (hsq _ s.2) q hq
  have hrv := lemma_3_8 hT hact hx hsx q hq v hv
  refine ⟨v, fun w hw => ?_⟩
  change w • v = v
  rcases hall ⟨w, hw⟩ with h | h | h | h <;> have h := congrArg Subtype.val h <;>
    simp only at h <;> rw [h]
  · exact one_smul _ _
  · exact hrv
  · exact hsv
  · change ((r : G) * s) • v = v
    rw [← smul_smul, hsv, hrv]

end Action

/-! # Part B: the arithmetic group `Γ = SO₃(ℤ[1/6])`

`ArithmeticTree` collects the facts about the subdivided Bruhat–Tits tree that the manuscript
proves in Lemmas 3.6, 4.1, 4.2, 4.3(b) and 4.4.  They are HYPOTHESES here.  No instance of this
structure is constructed in this project. -/

/-- UNPROVED INPUT.  A tree with an action of `Γ`, a root `x₀` with stabilizer `O`, an adjacent
midpoint `m` with stabilizer `D`, and transitivity on the edges. -/
structure ArithmeticTree {V : Type*} [MulAction Gam V] (T : SimpleGraph V) (old : V → Prop)
    (x₀ m : V) : Prop where
  /-- Lemma 3.6 and Section 3.5: `T'` is a tree. -/
  tree : T.IsTree
  /-- `Γ` acts by automorphisms … -/
  acts : ActsOn Gam T
  /-- … and preserves the two kinds of vertices. -/
  pres : ∀ (g : Gam) x, old (g • x) ↔ old x
  root_old : old x₀
  /-- Every edge joins an old vertex to a midpoint. -/
  kinds : ∀ x y, T.Adj x y → (old x ↔ ¬ old y)
  /-- A midpoint has two neighbors. -/
  two : ∀ w, ¬ old w → ∀ y₁ y₂ y₃, T.Adj w y₁ → T.Adj w y₂ → T.Adj w y₃ →
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃
  /-- Lemma 4.1: `Γ_{x₀} = O`. -/
  stab_root : MulAction.stabilizer Gam x₀ = Octa.subgroupOf Gam
  /-- Lemma 4.3(b): `Γ_m = K ∪ zK = D`. -/
  stab_mid : MulAction.stabilizer Gam m = Dih.subgroupOf Gam
  /-- Lemmas 4.2 and 4.4: every edge is a translate of `{x₀, m}`. -/
  flag : ∀ y w, old y → T.Adj y w → ∃ g : Gam, y = g • x₀ ∧ w = g • m

section Bridge
variable {V : Type*} [MulAction Gam V]

theorem mem_stab_smul {x : V} {g r : Gam} :
    r ∈ MulAction.stabilizer Gam (g • x) ↔ g⁻¹ * r * g ∈ MulAction.stabilizer Gam x := by
  simp only [MulAction.mem_stabilizer_iff, ← smul_smul]
  exact (inv_smul_eq_iff).symm

theorem isInvol_coe {r : Gam} : IsInvol (r : SO3) ↔ IsInvol r := by
  unfold IsInvol
  rw [← Subgroup.coe_mul, OneMemClass.coe_eq_one, ne_eq, OneMemClass.coe_eq_one]

/-- Transport of a KS coloring from `H ≤ SO₃(ℚ)` to a conjugate stabilizer in `Γ`. -/
theorem isKS_transport {H : Subgroup SO3} {x : V}
    (hx : MulAction.stabilizer Gam x = H.subgroupOf Gam) (g : Gam) {F : SO3 → Bool}
    (hF : IsKS H F) :
    IsKS (MulAction.stabilizer Gam (g • x)) (fun r => F (g⁻¹ * r * g : Gam)) := by
  intro r s hr hs hri hsi hne hc
  rw [mem_stab_smul, hx, Subgroup.mem_subgroupOf] at hr hs
  have e1 : ∀ r, g⁻¹ * r * g = g⁻¹ * r * g⁻¹⁻¹ := by simp
  have hm : (g⁻¹ * (r * s) * g : Gam) = (g⁻¹ * r * g) * (g⁻¹ * s * g) := by group
  have hm' : (g⁻¹ * (s * r) * g : Gam) = (g⁻¹ * s * g) * (g⁻¹ * r * g) := by group
  have := hF _ _ hr hs (isInvol_coe.2 (by rw [e1]; exact hri.conj _))
    (isInvol_coe.2 (by rw [e1]; exact hsi.conj _))
    (fun h => hne (by simpa using Subtype.ext h))
    (by rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← hm, ← hm', hc])
  rw [← Subgroup.coe_mul, ← hm] at this
  exact this

/-- Transport in the other direction. -/
theorem isKS_transport' {H : Subgroup SO3} (hH : H ≤ Gam) {x : V}
    (hx : MulAction.stabilizer Gam x = H.subgroupOf Gam) (g : Gam) {f : Gam → Bool}
    (hf : IsKS (MulAction.stabilizer Gam (g • x)) f) :
    ∃ F : SO3 → Bool, IsKS H F ∧ ∀ r : Gam, F r = f (g * r * g⁻¹) := by
  classical
  let F : SO3 → Bool := fun r => if h : r ∈ Gam then f (g * ⟨r, h⟩ * g⁻¹) else false
  have hFv : ∀ r : Gam, F r = f (g * r * g⁻¹) := fun r => by simp [F]
  refine ⟨F, ?_, hFv⟩
  intro r s hr hs hri hsi hne hc
  obtain ⟨r, rfl⟩ : ∃ r' : Gam, (r' : SO3) = r := ⟨⟨r, hH hr⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Gam, (s' : SO3) = s := ⟨⟨s, hH hs⟩, rfl⟩
  have hmem : ∀ r : Gam, (r : SO3) ∈ H →
      g * r * g⁻¹ ∈ MulAction.stabilizer Gam (g • x) := by
    intro r hr
    rw [mem_stab_smul, hx, Subgroup.mem_subgroupOf]
    have : g⁻¹ * (g * r * g⁻¹) * g = r := by group
    rw [this]; exact hr
  have hc' : r * s = s * r := Subtype.ext (by simpa using hc)
  have hm : g * r * g⁻¹ * (g * s * g⁻¹) = g * (r * s) * g⁻¹ := by group
  have hm' : g * s * g⁻¹ * (g * r * g⁻¹) = g * (s * r) * g⁻¹ := by group
  have := hf _ _ (hmem r hr) (hmem s hs) ((isInvol_coe.1 hri).conj g) ((isInvol_coe.1 hsi).conj g)
    (fun h => hne (by simpa using h)) (by rw [hm, hm', hc'])
  rw [hm] at this
  rw [← Subgroup.coe_mul, hFv, hFv, hFv]
  exact this

variable {T : SimpleGraph V} {old : V → Prop} {x₀ m : V}

/-- The involutions of the edge group of `{g x₀, g m}` are the conjugates of `s₁, s₂, s₃`. -/
theorem ArithmeticTree.edge_invol (A : ArithmeticTree T old x₀ m) (g r : Gam) :
    (r ∈ edgeGroup Gam (g • x₀) (g • m) ∧ IsInvol r) ↔
      ∃ i, ((g⁻¹ * r * g : Gam) : SO3) = sK 0 i := by
  have e1 : g⁻¹ * r * g = g⁻¹ * r * g⁻¹⁻¹ := by simp
  rw [← invol_Kline_iff 0, isInvol_coe, e1, isInvol_conj_iff, ← e1]
  refine and_congr ?_ Iff.rfl
  rw [Subgroup.mem_inf, mem_stab_smul, mem_stab_smul, A.stab_root, A.stab_mid,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, ← Subgroup.mem_inf, Octa_inf_Dih]

/-- (E1)–(E3) hold for `Γ`: the hypotheses of Part A follow from `ArithmeticTree` and the
lemmas 4.6, 4.7, 4.8 proved in the LOCAL file. -/
theorem ArithmeticTree.localData (A : ArithmeticTree T old x₀ m) :
    LocalData Gam T old x₀ where
  tree := A.tree
  acts := A.acts
  root_old := A.root_old
  kinds := A.kinds
  two := A.two
  root_ks := by
    obtain ⟨F, hF, -⟩ := lemma_4_7 0 (fun _ => false) ⟨0, rfl⟩
    have := isKS_transport A.stab_root 1 hF
    rw [one_smul] at this
    exact ⟨_, this⟩
  E1 := by
    intro y w hy hyw f hf hall
    obtain ⟨g, rfl, rfl⟩ := A.flag y w hy hyw
    obtain ⟨F, hF, hFv⟩ := isKS_transport' Octa_le_Gam A.stab_root g hf
    obtain ⟨i, hi⟩ := lemma_4_6 F hF 0
    have hs : sK 0 i ∈ Gam := Octa_le_Gam ((invol_Kline_iff 0 _).2 ⟨i, rfl⟩).1.1
    have hr := (A.edge_invol g (g * ⟨sK 0 i, hs⟩ * g⁻¹)).2 ⟨i, by
      have : g⁻¹ * (g * ⟨sK 0 i, hs⟩ * g⁻¹) * g = ⟨sK 0 i, hs⟩ := by group
      rw [this]⟩
    have h1 := hall _ hr.1 hr.2
    rw [← hFv, hi] at h1
    exact Bool.noConfusion h1
  E2 := by
    intro y w hy hyw f₀ hf₀
    obtain ⟨g, rfl, rfl⟩ := A.flag y w hy hyw
    have hs : ∀ i, sK 0 i ∈ Gam := fun i =>
      Octa_le_Gam ((invol_Kline_iff 0 _).2 ⟨i, rfl⟩).1.1
    let ξ : Fin 3 → Bool := fun i => f₀ (g * ⟨sK 0 i, hs i⟩ * g⁻¹)
    have hξr : ∀ r : Gam, ∀ i, ((g⁻¹ * r * g : Gam) : SO3) = sK 0 i → f₀ r = ξ i := by
      intro r i h
      have h' : (⟨sK 0 i, hs i⟩ : Gam) = g⁻¹ * r * g := Subtype.ext h.symm
      simp only [ξ, h']
      congr 1; group
    have hξ : ∃ i, ξ i = false := by
      by_contra hcon
      push Not at hcon
      apply hf₀
      intro r hr hri
      obtain ⟨i, hi⟩ := (A.edge_invol g r).1 ⟨hr, hri⟩
      rw [hξr r i hi]
      simpa using hcon i
    obtain ⟨F, hF, hFs⟩ := lemma_4_7 0 ξ hξ
    refine ⟨_, isKS_transport A.stab_root g hF, fun r hr hri => ?_⟩
    obtain ⟨i, hi⟩ := (A.edge_invol g r).1 ⟨hr, hri⟩
    change F (g⁻¹ * r * g : Gam) = _
    rw [hi, hFs, hξr r i hi]
  E3 := by
    intro y w hy hyw f₀
    obtain ⟨g, rfl, rfl⟩ := A.flag y w hy hyw
    have hs : ∀ i, sK 0 i ∈ Gam := fun i =>
      Octa_le_Gam ((invol_Kline_iff 0 _).2 ⟨i, rfl⟩).1.1
    let ξ : Fin 3 → Bool := fun i => f₀ (g * ⟨sK 0 i, hs i⟩ * g⁻¹)
    have hξr : ∀ r : Gam, ∀ i, ((g⁻¹ * r * g : Gam) : SO3) = sK 0 i → f₀ r = ξ i := by
      intro r i h
      have h' : (⟨sK 0 i, hs i⟩ : Gam) = g⁻¹ * r * g := Subtype.ext h.symm
      simp only [ξ, h']
      congr 1; group
    obtain ⟨F, hF, hFs⟩ := lemma_4_8 ξ
    refine ⟨_, isKS_transport A.stab_mid g hF, fun r hr hri => ?_⟩
    obtain ⟨i, hi⟩ := (A.edge_invol g r).1 ⟨hr, hri⟩
    change F (g⁻¹ * r * g : Gam) = _
    rw [hi, hFs, hξr r i hi]

/-- CONDITIONAL: if the tree of the manuscript exists, `Γ` has a KS coloring. -/
theorem isKS_Gam_of_arithmeticTree (A : ArithmeticTree T old x₀ m) : ∃ f, IsKS Gam f := by
  classical
  obtain ⟨f, hf⟩ := global_coloring A.localData
    (kleinFour_fixes_vertex A.tree A.acts A.kinds A.pres)
  refine ⟨fun r => if h : r ∈ Gam then f ⟨r, h⟩ else false, ?_⟩
  intro r s hr hs hri hsi hne hc
  have := hf ⟨r, hr⟩ ⟨s, hs⟩ trivial trivial (isInvol_coe.1 hri) (isInvol_coe.1 hsi)
    (fun h => hne (congrArg Subtype.val h)) (Subtype.ext hc)
  simp only [hr, hs, Gam.mul_mem hr hs, dif_pos]
  exact this

/-- CONDITIONAL: T1 follows from the existence of the tree described by `ArithmeticTree`.
This is NOT a proof of T1: `ArithmeticTree` is an unproved hypothesis. -/
theorem T1Statement_of_arithmeticTree (A : ArithmeticTree T old x₀ m) : T1Statement :=
  T1Statement_of_isKS_Gam (isKS_Gam_of_arithmeticTree A)

end Bridge
end KSProbe
