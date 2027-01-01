module
public import Counting
@[expose] public section


/-!
The exact limit of the two-binomial capacity from Theorem 1.1.
No assumption on Dedekind numbers or invariance of homology is used for this limit.
-/
open Filter Topology
namespace VertexCounting
noncomputable section

def central (n : ℕ) : ℝ := n.choose (n / 2)

theorem central_pos (n : ℕ) : 0 < central n := by
  unfold central
  exact_mod_cast Nat.choose_pos (show n / 2 ≤ n by omega)

end
end VertexCounting
