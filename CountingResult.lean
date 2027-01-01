module
public import TopologyBridge
public import ZLogLog
public import Asymptotic
@[expose] public section


/-!
Unconditional Dedekind asymptotic and upper bound for homotopy types.
Counting distinct homology orders has matching lower and upper bounds
without a comparison theorem. The last result states the remaining
comparison hypothesis explicitly.
-/
open Filter Topology Asymptotics
namespace VertexCounting
noncomputable section

theorem dedekind_limit : Kleitman :=
  BooleanChains.kleitman fun n hn => (central_sq n hn).2

end
end VertexCounting
#print axioms VertexCounting.dedekind_limit
