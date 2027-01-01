module
public import Inventory
public import Trace
public import Hidden
@[expose] public section

noncomputable section
namespace OB

/-- Remaining geometric obligation. Its fields require concrete oriented
triangles, elementary integer elimination and local incidence witnesses.
There is no assumption about the resulting homology, deck or its cardinality. -/
def Construction {I J : Type} (n : ℕ) (d : J → I → ℕ) :=
  ∃ (P K T B : Type) (_ : Fintype P) (_ : Fintype K) (_ : Fintype T) (_ : Fintype B)
    (_ : DecidableEq P) (_ : DecidableEq K) (_ : DecidableEq T)
    (_ord : LinearOrder (Switch.Site P K))
    (g : Switch.Data P K) (blocks : B → Switch.Block P K) (bits : J → K → Bool)
    (X : J → Complex (Switch.Site P K) T),
    Fintype.card (Switch.Site P K) = n ∧ 3 ≤ n ∧
    (∀ j, Nonempty (Circuit.Plan (X j) (d j))) ∧
    ∀ j, Switch.Inventory (X j) g blocks (bits j)

theorem from_construction {I J : Type} [Fintype I] {n : ℕ} {d : J → I → ℕ}
    (c : Construction n d) : Build n d := by
  obtain ⟨P,K,T,B,fp,fk,ft,fb,dp,dk,dt,ord,g,blocks,bits,X,nv,hn,p,w⟩ := c
  exact ⟨P,K,T,fp,fk,ft,dp,dk,dt,ord,g,Switch.staticPart blocks,bits,X,nv,hn,
    fun j => ⟨Circuit.checked (p j).some⟩,fun j => Switch.histogram (w j)⟩

def VPlan := ∀ (J I : Type) [Fintype J] [Fintype I] [Nonempty I]
    (k : I → ℕ) (n : ℕ) (d : J → I → ℕ),
    (∀ i, 2 ≤ k i) → (∀ j i, 0 < d j i ∧ d j i < 2^(k i)) →
    cost (Fintype.card I) (∑ i, k i) ≤ n → Construction n d
def UPlan := ∀ (n k : ℕ), 4 ≤ k → 5*k+2 ≤ n →
    Construction n (fun j : Fin (2^k - 1) => fun _ : Unit => j.val + 1)

theorem linkV (v : VPlan) : VGeometry :=
  fun J I _ _ _ k n d hk hd hn => from_construction (v J I k n d hk hd hn)
theorem linkU (u : UPlan) : UGeometry :=
  fun n k hk hn => from_construction (u n k hk hn)

theorem V (v : VPlan) {J : Type} [Fintype J] (G : J → Type)
    [∀ j, AddCommGroup (G j)] [∀ j, Finite (G j)] :
    ∃ N, ∀ n ≥ N, Realizes n G := C05 (linkV v) G

theorem quantitative (v : VPlan) {I : Type} [Fintype I] [Nonempty I]
    (k : I → ℕ) (n : ℕ) (hk : ∀ i, 2 ≤ k i)
    (hn : cost (Fintype.card I) (∑ i, k i) ≤ n) :
    Realizes n (fun x : Words k => ProdC (orders k x)) := C04 (linkV v) k n hk hn

theorem exponential (u : UPlan) (n : ℕ) (hn : 22 ≤ n) :
    Many n (2^((n-2)/5)-1) := C03 (linkU u) n hn

theorem unbounded (u : UPlan) (m : ℕ) : ∃ n b, m ≤ b ∧ Many n b :=
  unbounded_from_layout (fun n k hk hn => assemble (linkU u n k hk hn)) m

theorem hidden (v : VPlan) {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (hn : 104*t^2 + 20*t + 1 ≤ n) :
    Fintype.card (Hidden.Bits t) = 2^t ∧
    Realizes n (fun x : Hidden.Bits t => Hidden.G x) ∧
    (∀ x : Hidden.Bits t, Fintype.card (Hidden.G x) = 2^(4*t^2)) ∧
    (∀ x : Hidden.Bits t, ∀ h ≤ t, Fintype.card (Profile.K h (Hidden.G x)) = 2^(2*t*h)) ∧
    ∀ x y : Hidden.Bits t, Nonempty (Hidden.G x ≃+ Hidden.G y) → x = y :=
  ⟨Hidden.manyBits t,Hidden.common (linkV v) ht n hn,Hidden.order,fun x _ le => Hidden.small x le,
    Hidden.distinguish⟩
end OB
