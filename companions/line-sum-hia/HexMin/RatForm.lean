import HexMin.Main
/-! The paper's definition takes minimality among nonzero *rational* kernel elements.  Clearing denominators shows that this
    agrees with `IsCircuit` (minimality among integer kernel elements). -/
namespace HexMin

def lineSumQ {D q : Nat} (h : Pt D q → Rat) (i : Fin D) (x : Pt D q) : Rat :=
  ((List.finRange q).map fun v => h (upd x i v)).sum

/-- circuit in the sense of the paper: integer kernel array, support minimal among nonzero rational kernel elements -/
def IsCircuitQ {D q : Nat} (g : Arr D q) : Prop :=
  InKer g ∧ (∃ x, g x ≠ 0) ∧
  ∀ h : Pt D q → Rat, (∀ i x, lineSumQ h i x = 0) → (∃ x, h x ≠ 0) → (∀ x, h x ≠ 0 → g x ≠ 0) → ∀ x, g x ≠ 0 → h x ≠ 0

theorem all_points (q : Nat) : ∀ D, ∃ l : List (Pt D q), ∀ x, x ∈ l := by
  intro D
  induction D with
  | zero => exact ⟨[fun i => i.elim0], fun x => by simp; funext i; exact i.elim0⟩
  | succ D ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(List.finRange q).flatMap fun v => l.map fun (y : Pt D q) => (fun i => if h : i.val = 0 then v else y ⟨i.val - 1, by omega⟩), ?_⟩
    intro x
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨x 0, List.mem_finRange _, fun i => x i.succ, hl _, ?_⟩
    funext i
    by_cases h : i.val = 0
    · simp only [h, dite_true]; congr 1; exact Fin.ext h.symm
    · simp only [h, dite_false]; congr 1; apply Fin.ext; simp; omega

theorem clear_den {α : Type} (h : α → Rat) (l : List α) : ∃ N : Nat, 0 < N ∧ ∀ x ∈ l, ∃ z : Int, (N : Rat) * h x = z := by
  induction l with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a l ih =>
    obtain ⟨N, hN, hl⟩ := ih
    refine ⟨N * (h a).den, Nat.mul_pos hN (h a).den_pos, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨N * (h x).num, ?_⟩
      have : ((h x).den : Rat) * h x = (h x).num := by
        have hd : ((h x).den : Rat) ≠ 0 := by
          intro h0; have : (h x).den = 0 := by exact_mod_cast h0
          exact (h x).den_nz this
        have e : h x = ((h x).num : Rat) / ((h x).den : Rat) := by
          have := Rat.num_divInt_den (h x); rw [Rat.divInt_eq_div] at this; exact this.symm
        generalize hn : (h x).num = nn at *; generalize hdd : (h x).den = dd at *
        rw [e]; grind
      rw [Rat.natCast_mul, Rat.mul_assoc, this, Rat.intCast_mul]; rfl
    · obtain ⟨z, hz⟩ := hl x hx
      refine ⟨(h a).den * z, ?_⟩
      rw [Rat.natCast_mul, Rat.mul_comm (N : Rat), Rat.mul_assoc, hz, Rat.intCast_mul]; rfl

theorem sum_cast (l : List Int) : ((l.sum : Int) : Rat) = (l.map fun z : Int => (z : Rat)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, List.map_cons, Rat.intCast_add, ih]

theorem sum_scale {β : Type} (c : Rat) (f : β → Rat) (l : List β) : (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

theorem isCircuit_iff_rat {D q} (g : Arr D q) : IsCircuit g ↔ IsCircuitQ g := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro h hk hne hs x hx
    obtain ⟨l, hl⟩ := all_points q D
    obtain ⟨N, hN, hz⟩ := clear_den h l
    obtain ⟨Z, hZ⟩ := Classical.axiomOfChoice (fun x => hz x (hl x))
    have hN' : (N : Rat) ≠ 0 := by
      intro h0; have : N = 0 := by exact_mod_cast h0
      omega
    have nz : ∀ x, Z x ≠ 0 ↔ h x ≠ 0 := by
      intro x; constructor
      · intro a b; apply a; have := hZ x; rw [b, Rat.mul_zero] at this; exact_mod_cast this.symm
      · intro a b; apply a; have := hZ x; rw [b] at this
        rcases Rat.mul_eq_zero.1 (this.trans (by rfl : ((0:Int):Rat) = 0)) with h | h
        · exact absurd h hN'
        · exact h
    refine (nz x).1 (h3 Z ?_ (by obtain ⟨y, hy⟩ := hne; exact ⟨y, (nz y).2 hy⟩) (fun y hy => hs y ((nz y).1 hy)) x hx)
    intro i x
    have e : ((lineSum Z i x : Int) : Rat) = (N : Rat) * lineSumQ h i x := by
      unfold lineSum lineSumQ
      rw [sum_cast, ← sum_scale, List.map_map]; congr 1
      apply List.map_congr_left; intro v _; exact (hZ _).symm
    rw [hk, Rat.mul_zero] at e; exact_mod_cast e
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro h hk hne hs x hx
    have cz : ∀ y, ((h y : Int) : Rat) ≠ 0 ↔ h y ≠ 0 := by
      intro y; constructor
      · intro a b; apply a; rw [b]; rfl
      · intro a b; apply a; exact_mod_cast b
    refine (cz x).1 (h3 (fun y => (h y : Rat)) ?_ (by obtain ⟨y, hy⟩ := hne; exact ⟨y, (cz y).2 hy⟩) (fun y hy => hs y ((cz y).1 hy)) x hx)
    intro i y
    have := hk i y
    have e : lineSumQ (fun y => ((h y : Int) : Rat)) i y = ((lineSum h i y : Int) : Rat) := by
      unfold lineSum lineSumQ; rw [sum_cast, List.map_map]; rfl
    rw [e, this]; rfl

/-- primitive circuit g of A_{q,D} in the paper's sense with kappa(g) = H/m = rho_q -/
def CriticalQ {D q : Nat} (g : Arr D q) : Prop :=
  IsCircuitQ g ∧ Primitive g ∧ ∃ H m : Nat, HasMax g H ∧ HasMin g m ∧ (H : Rat) / m = if q = 3 then 3 else ((((q-1)/2 : Nat) : Rat) + 1) / ((q-1)/2 : Nat)

theorem ratio_iff {q H m : Nat} (hq : 3 ≤ q) (hm : 0 < m) :
    ((H : Rat) / m = if q = 3 then 3 else ((((q-1)/2 : Nat) : Rat) + 1) / ((q-1)/2 : Nat)) ↔ H * rhoDen q = rhoNum q * m := by
  have hm' : (m : Rat) ≠ 0 := by
    intro h; have : m = 0 := by exact_mod_cast h
    omega
  unfold rhoDen rhoNum
  by_cases h3 : q = 3
  · simp only [h3, ite_true]
    rw [Nat.mul_one]
    constructor
    · intro h
      have : (H : Rat) = 3 * m := by grind
      exact_mod_cast this
    · intro h; rw [h, Rat.natCast_mul]; grind
  · simp only [h3, ite_false]
    generalize hr : (q-1)/2 = r
    have hr0 : (r : Rat) ≠ 0 := by
      intro h; have : r = 0 := by exact_mod_cast h
      omega
    constructor
    · intro h
      have : (H : Rat) * r = (r + 1) * m := by grind
      exact_mod_cast this
    · intro h
      have : (H : Rat) * r = (r + 1) * m := by exact_mod_cast h
      grind

/-- **Main theorem, in the paper's definitions.** -/
theorem dmin_spec_paper (q : Nat) (hq : 3 ≤ q) :
    (∃ g : Arr (dmin q) q, CriticalQ g) ∧ ∀ D, D < dmin q → ¬ ∃ g : Arr D q, CriticalQ g := by
  obtain ⟨⟨g, ⟨h1, H, m, h2, h3, h4⟩, h5⟩, hno⟩ := dmin_spec q hq
  refine ⟨⟨g, (isCircuit_iff_rat g).1 h1, h5, H, m, h2, h3, (ratio_iff hq h3.pos).2 h4⟩, ?_⟩
  rintro D hD ⟨g, h1, _, H, m, h2, h3, h4⟩
  exact hno D hD ⟨g, (isCircuit_iff_rat g).2 h1, H, m, h2, h3, (ratio_iff hq h3.pos).1 h4⟩

end HexMin
