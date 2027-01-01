module
public import Separation
@[expose] public section

namespace Interference
abbrev Z := Int
def tot (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => tot f n + f n
def sum (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => sum f n + f n
def digit (b : Nat → Bool) (y : Nat → Int) (i : Nat) : Int := if b i then y i else 0

-- Each old contribution is signed or absent. True means use the output port.
def sg (s : Option Bool) (z : Int) : Int :=
  match s with
  | none => 0
  | some true => z
  | some false => -z
structure System where
  sign : Nat → Nat → Option Bool
  out : Nat → Nat → Bool
def Yterm (a : System) (y : Nat → Int) (t j : Nat) :=
  sg (a.sign t j) (if a.out t j then 8*y j else y j)
def Xterm (a : System) (y x : Nat → Int) (b : Nat → Bool) (t j : Nat) :=
  sg (a.sign t j) (if a.out t j then 32*x j + digit b y j else x j)

structure Run (a : System) (N : Nat) (y x : Nat → Int) (b : Nat → Bool) : Prop where
  init : y 0 = 1 ∧ x 0 = 1
  slow : ∀ t, t < N → y (t+1) = 8*y t + sum (Yterm a y t) t
  fast : ∀ t, t < N → x (t+1) = 32*x t + digit b y t + sum (Xterm a y x b t) t

def mag (y : Nat → Int) (j : Nat) := (y j).natAbs
def gap (x z : Nat → Int) (j : Nat) := (x j - z j).natAbs
def err (b c : Nat → Bool) (y : Nat → Int) (j : Nat) : Nat :=
  if b j = c j then 0 else mag y j

variable {a : System} {N : Nat} {y x z : Nat → Int} {b c : Nat → Bool}

theorem sy (a : System) (y : Nat → Int) (t n : Nat) :
    (sum (Yterm a y t) n).natAbs ≤ 8*tot (mag y) n := by
  induction n with
  | zero => simp [sum,tot]
  | succ n ih =>
    rw [sum,tot]
    have h : (Yterm a y t n).natAbs ≤ 8*mag y n := by
      unfold Yterm mag
      cases a.sign t n with
      | none => simp [sg]
      | some s => cases s <;> simp only [sg] <;> split <;> omega
    omega

theorem sx (a : System) (y x : Nat → Int) (b : Nat → Bool) (t n : Nat) :
    (sum (Xterm a y x b t) n).natAbs ≤ 32*tot (mag x) n + tot (mag y) n := by
  induction n with
  | zero => simp [sum,tot]
  | succ n ih =>
    rw [sum,tot,tot]
    have h : (Xterm a y x b t n).natAbs ≤ 32*mag x n + mag y n := by
      unfold Xterm mag digit
      cases a.sign t n with
      | none => simp [sg]
      | some s => cases s <;> cases a.out t n <;> cases b n <;> simp [sg] <;> omega
    omega

theorem pos (H : Run a N y x b) (t : Nat) (ht : t ≤ N) :
    0 < y t ∧ y t ≤ x t ∧ 3 * tot (mag y) t ≤ mag y t ∧
    15 * tot (mag x) t ≤ mag x t ∧ tot (mag y) t ≤ tot (mag x) t := by
  induction t with
  | zero => simp [H.init.1,H.init.2,mag,tot]
  | succ t ih =>
    have p := ih (by omega)
    have h := H.slow t ht
    have g := H.fast t ht
    have i := sy a y t t
    have j := sx a y x b t t
    have d : 0 ≤ digit b y t ∧ digit b y t ≤ y t := by unfold digit; split <;> omega
    rw [tot,tot]
    unfold mag at *
    omega

theorem sd (a : System) (y x z : Nat → Int) (b c : Nat → Bool) (t n : Nat) :
    (sum (Xterm a y x b t) n - sum (Xterm a y z c t) n).natAbs ≤
      32*tot (gap x z) n + tot (err b c y) n := by
  induction n with
  | zero => simp [sum,tot]
  | succ n ih =>
    rw [sum,sum,tot,tot]
    have h : (Xterm a y x b t n - Xterm a y z c t n).natAbs ≤
        32*gap x z n + err b c y n := by
      unfold Xterm gap err mag digit
      cases a.sign t n with
      | none => simp [sg]
      | some s =>
        cases s <;> cases a.out t n <;> cases b n <;> cases c n <;> simp [sg] <;> omega
    omega

theorem inject (H : Run a N y x b) (G : Run a N y z c)
    (same : (x N).natAbs = (z N).natAbs) : ∀ j, j < N → b j = c j := by
  have law (t : Nat) (ht : t < N) :
      (gap x z (t+1) ≤ 32*gap x z t + 32*tot (gap x z) t + tot (err b c y) (t+1)) ∧
      (32*gap x z t ≤ gap x z (t+1) + 32*tot (gap x z) t + tot (err b c y) (t+1)) ∧
      (gap x z t = 0 → tot (gap x z) t = 0 → tot (err b c y) t = 0 →
        gap x z (t+1) = err b c y t) := by
    have h := H.fast t ht
    have g := G.fast t ht
    have e := sd a y x z b c t t
    have f : (digit b y t - digit c y t).natAbs = err b c y t := by
      unfold digit err mag
      cases b t <;> cases c t <;> simp
    rw [tot]
    unfold gap at *
    omega
  apply separate (d := gap x z) (p := tot (gap x z)) (y := mag y) (u := tot (err b c y))
  · constructor
    · simp [gap,mag,tot,H.init.1,H.init.2,G.init.2]
    · intro t ht
      have p := pos H t (by omega)
      have h := H.slow t ht
      have i := sy a y t t
      unfold mag at *
      omega
    · intros; rfl
    · intros; rfl
    · exact fun t ht => (law t ht).2.1
    · exact fun t ht => (law t ht).2.2
  · have p := pos H N (by omega)
    have q := pos G N (by omega)
    unfold gap
    omega
#print axioms inject
end Interference
