import Residues

/-! Finite tables evaluated in the Lean kernel. The even and odd
parts are separately constrained by the triangle inequality. With
p=19 there are 19^3 tuples in each outer check. -/
namespace PteEleven.Tables

def dist0 (p x : ℕ) := min (x%p) (p-x%p)
def ev (p u v w : ℕ) := dist0 p u + ((List.range (p/2)).map (fun j =>
    let y := (j+1)*(j+1)
    dist0 p (2*(u+y*(v+y*w))))).sum
def ob (p a b c d : ℕ) := ((List.range (p/2)).map (fun j =>
    let y := (j+1)*(j+1)
    dist0 p (2*(j+1)*(a+y*(b+y*(c+y*d)))))).sum
def full (p u a b c d : ℕ) := dist0 p u + ((List.range (p/2)).map (fun j =>
    let y := (j+1)*(j+1)
    let t := (a+y*(b+y*(c+y*d)))
    dist0 p (u+(j+1)*t) + dist0 p (u+(p-1-j)*t))).sum

def offsets (p : ℕ) := [0,1,p-1,p/2,p/2+1]
def first (p u v w : ℕ) :=
  decide (22 < ev p u v w) || (v == 0 && w == 0 && (offsets p).contains u)
def second (p a b c d : ℕ) :=
  decide (22 < ob p a b c d) || ((offsets p).all fun u => decide (22 < full p u a b c d))

set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem even19 : ((List.range 19).all fun a => (List.range 19).all fun b =>
    (List.range 19).all (first 19 a b)) = true := by decide +kernel

theorem odd19 : ((List.range 19).all fun a => (List.range 19).all fun b =>
    (List.range 19).all fun c => second 19 a b c 1) = true := by decide +kernel

theorem even17 : ((List.range 17).all fun a => (List.range 17).all fun b =>
    first 17 a b 0) = true := by decide +kernel

theorem odd17 : ((List.range 17).all fun a => (List.range 17).all fun b =>
    second 17 a b 1 0) = true := by decide +kernel

theorem linear13 : ((List.range 13).all fun a =>
    decide (22 < full 13 a 1 0 0 0)) = true := by decide +kernel

theorem exclusion {p u v w a b c d : ℕ} (h₁ : first p u v w = true)
    (h₂ : second p a b c d = true) (he : ev p u v w ≤ 22) (ho : ob p a b c d ≤ 22) :
    v = 0 ∧ w = 0 ∧ 22 < full p u a b c d := by
  simp only [first,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem] at h₁
  simp only [second,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h₂
  obtain ⟨⟨rfl,rfl⟩,hu⟩ := h₁.resolve_left (not_lt.mpr he)
  exact ⟨rfl,rfl,h₂.resolve_left (not_lt.mpr ho) _ hu⟩
end PteEleven.Tables
#print axioms PteEleven.Tables.even19
#print axioms PteEleven.Tables.odd19
