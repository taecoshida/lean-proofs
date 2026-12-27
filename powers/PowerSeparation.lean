import PowerLimit
open Finset HomotopyTypes Kalai Assembly VertexCost Nibble.Blocks
open scoped Classical
namespace PowerPack
noncomputable section
variable {m d k : ℕ} {J : Type} {q : Bool} {G : Type} [AddCommGroup G]

open Real Filter Topology HomotopyTypes.Blocks
variable {r u : ℕ}


theorem elementary (hd : 6 ≤ d) (q : Bool) :
    base d ≤ fast d (gamma q d (ZMod 2)) := by
  refine ge_of_tendsto (power_limit (ZMod 2) q (by omega : 2 ≤ d)) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have : NeZero r := ⟨by omega⟩
  have h := elementary_normalized q hd r
  change base d ≤ (cost q d (PowG (ZMod 2) r) : ℝ) / x d (PowG (ZMod 2) r) at h
  rw [x,power_log (ZMod 2)] at h
  exact h

def single (G : Type) [AddCommGroup G] : G ≃+ PowG G 1 where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i; exact congrArg f (Subsingleton.elim 0 i)
  map_add' _ _ := rfl

theorem fast_group (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (hlt : a < L d) :
    ∃ G : GroupSample, ∀ q, fast d (gamma q d G.carrier) ≤ fast d a := by
  obtain ⟨n,T,ht,hc,hu⟩ := high_order (by omega : 1 ≤ d) ha hlt 0
  let G := Homology T d
  have hp : 1 < Nat.card G := hc
  have : Finite G := (Nat.card_pos_iff.mp (zero_lt_one.trans hp)).2
  let := Fintype.ofFinite G
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
  refine ⟨⟨G,inferInstance,inferInstance,inferInstance⟩,?_⟩
  intro q
  have h' : treeAt d (PowG G 1) n := by
    obtain ⟨K,h,hf,hr,⟨e⟩⟩ := ht
    exact ⟨K,h,hf,hr,⟨e.trans (single G)⟩⟩
  have h₁ := normalized_upper (by omega : 1 ≤ d) ha (PowG G 1) h'
    (by rw [power_log G,Nat.cast_one,one_mul]; exact hu) q
  rw [x,power_log G] at h₁
  exact (lower G q hd (by decide : 1 ≤ 1)).trans h₁

/-- A single group works for both minima, in each dimension at least six. -/
theorem separated_limits (hd : 6 ≤ d) :
    ∃ G : GroupSample, ∀ q, ∃ a b : ℝ, a < b ∧
      Tendsto (ratio q d G.carrier) atTop (𝓝 a) ∧
      Tendsto (ratio q d (ZMod 2)) atTop (𝓝 b) := by
  obtain ⟨a,ha,hlt,hsep⟩ := strict_gap hd
  have hd' : 2 ≤ d := by omega
  obtain ⟨G,h⟩ := fast_group hd' ha hlt
  exact ⟨G,fun q => ⟨_,_,lt_of_le_of_lt (h q) (hsep.trans_le (elementary hd q)),
    power_limit G.carrier q hd',power_limit (ZMod 2) q hd'⟩⟩

#print axioms separated_limits
end
end PowerPack
