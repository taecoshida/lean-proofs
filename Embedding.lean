module
public import Network
@[expose] public section

/-! Every edge and triangle gets the same k extra vertices,
ordered after the graph. The least vertex is reserved as the cone point. -/
open Finset HomotopyTypes
namespace Triangular
abbrev Vertex (n k : ℕ) := Fin (n+k+1)
def vert (n k i : ℕ) : Vertex n k := ⟨min i n, by omega⟩
def v (n k i : ℕ) : Vertex n k := vert n k (i+1)
def pad (n k : ℕ) : Finset (Vertex n k) := Ioi (vert n k n)
def edge (n k : ℕ) (p : Edge) : Finset (Vertex n k) := insert (v n k p.1) (insert (v n k p.2) (pad n k))
def tri (n k : ℕ) (t : Tri) : Finset (Vertex n k) :=
  insert (v n k t.1) (edge n k t.2)

variable {n k i j : ℕ}
@[simp] theorem pad_card : (pad n k).card = k := by
  rw [pad,Fin.card_Ioi]
  simp [vert]

@[simp] theorem outside : v n k i ∉ pad n k := by
  simp only [pad,mem_Ioi,Fin.lt_def,v,vert,not_lt]
  omega
@[simp] theorem base_outside : (⊥ : Vertex n k) ∉ pad n k := by simp [pad]

theorem vpos (hi : i < n) : (⊥ : Vertex n k) ≠ v n k i := by
  intro h
  have : 0 = min (i+1) n := congrArg Fin.val h
  omega
theorem vlt (h : i < j) (hj : j < n) : v n k i < v n k j := by
  change min (i+1) n < min (j+1) n
  omega
theorem vle {a : Vertex n k} (ha : a ∈ pad n k) : v n k i < a := by
  have hh := mem_Ioi.mp ha
  apply lt_of_le_of_lt _ hh
  change min (i+1) n ≤ min n n
  omega

def sorted (n : ℕ) (p : Edge) := p.1 < p.2 ∧ p.2 < n
def ordered (n : ℕ) (t : Tri) := t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n

theorem edge_spec {p : Edge} (hp : sorted n p) :
    (⊥ : Vertex n k) ∉ edge n k p ∧ (edge n k p).card = k+2 := by
  have he := (vlt (k:=k) hp.1 hp.2).ne
  simp [edge,vpos (hp.1.trans hp.2),vpos hp.2,he]
theorem tri_spec {t : Tri} (ht : ordered n t) :
    (tri n k t).card = k+2+1 ∧ (⊥ : Vertex n k) ∉ tri n k t := by
  have ha := (vlt (k:=k) ht.1 (ht.2.1.trans ht.2.2)).ne
  have hb := (vlt (k:=k) (ht.1.trans ht.2.1) ht.2.2).ne
  have hc := (vlt (k:=k) ht.2.1 ht.2.2).ne
  simp [tri,edge,vpos (ht.1.trans (ht.2.1.trans ht.2.2)),vpos (ht.2.1.trans ht.2.2),
    vpos ht.2.2,ha,hb,hc]

theorem vinj (hi : i < n) (hj : j < n) (he : v n k i = v n k j) : i = j := by
  have : min (i+1) n = min (j+1) n := congrArg Fin.val he
  omega

theorem edge_inj {p q : Edge} (hp : sorted n p) (hq : sorted n q)
    (he : edge n k p = edge n k q) : p = q := by
  have a : v n k p.1 ∈ edge n k q := he ▸ mem_insert_self _ _
  have b : v n k q.1 ∈ edge n k p := he.symm ▸ mem_insert_self _ _
  have c : v n k p.2 ∈ edge n k q := he ▸ mem_insert_of_mem (mem_insert_self _ _)
  simp only [edge,mem_insert,outside,or_false] at a b c
  have h₁ := vlt (k:=k) hp.1 hp.2
  have h₂ := vlt (k:=k) hq.1 hq.2
  have eq : v n k p.1 = v n k q.1 := by
    rcases a with ha|ha
    · exact ha
    rcases b with hb|hb <;> order
  refine Prod.ext (vinj (hp.1.trans hp.2) (hq.1.trans hq.2) eq) (vinj (k:=k) hp.2 hq.2 ?_)
  exact c.resolve_left (by intro h; order)

end Triangular
