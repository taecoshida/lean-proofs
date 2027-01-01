module
public import Cyclic
public import Readout
@[expose] public section

open Finset HomotopyTypes Interference VertexCounting
namespace N
variable {n r L : ℕ} [NeZero n]
namespace Frame
noncomputable def obj (P : Frame n r L) (b : ℕ → Bool) : OnVertices n :=
  ⟨P.K b, by
    intro G hg F sub
    rcases eq_or_ne F G with e|e
    · exact e.symm ▸ hg
    left
    have := card_lt_card (sub.ssubset_of_ne e)
    have := HomotopyTypes.card_le (P.extras b) hg
    omega, fun v => Or.inl (by simp)⟩
theorem many (P : Frame n r L) : 2^L ≤ h n := by
  let bits (w : Fin L → Bool) (i : ℕ) := if hi : i < L then w ⟨i,hi⟩ else false
  apply Short.countByOrder (NeZero.pos n) (Nat.zero_lt_succ r) P.sys (slow P.sys)
      (fun w => P.obj (bits w)) (fun w => fast P.sys (bits w))
      (fun w => runs P.sys (bits w) L)
  intro w
  exact P.cardinal (bits w)
end Frame
def B (m : ℕ) := m.choose (m/2)
theorem build {m : ℕ} (hm : 4 ≤ m) (eq : n = m+42) :
    2^(B m-1) ≤ h n := by
  let u : Fin (m+1) ↪ Fin n :=
    ⟨fun i => ⟨i.val+41,by omega⟩,fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let U := univ.map u
  have size : U.card = m+1 := by simp [U]
  obtain ⟨Q,sub,hq⟩ := Finset.exists_subset_card_eq (s := U) (show m/2+1 ≤ U.card by omega)
  obtain ⟨A,F,_,hp⟩ := Path.lists m U Q (m/2) size sub hq
  have pos : 0 < B m := Nat.choose_pos (by omega)
  have hp' : Path.Good U (m/2) (B m-1+1) A F := by rw [Nat.sub_add_cancel pos]; exact hp
  let w : V → Fin n := fun i => ⟨i.val+1,by have := i.isLt; omega⟩
  refine Frame.many (n:=n) (r:=m/2) ⟨U,A,F,hp',w,?_,?_,?_⟩
  · intro a b hab
    exact Nat.add_lt_add_right hab 1
  · intro a ha b
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    change b.val+1 < i.val+41
    have := b.isLt
    omega
  · intro a; exact Nat.zero_lt_succ _
theorem step (n : ℕ) : B (n+1) ≤ 2 * B n := by
  unfold B
  generalize (n+1)/2 = k
  have h := Nat.choose_le_middle 0 n
  cases k with
  | zero => simp at h ⊢; omega
  | succ j =>
    rw [Nat.choose_succ_succ]
    have h1 := Nat.choose_le_middle j n
    have h2 := Nat.choose_le_middle j.succ n
    omega

theorem shift (m a : ℕ) : B (m+a) ≤ 2^a * B m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_right_comm]
    exact (step (m+a)).trans (by omega)


omit [NeZero n] in
theorem strong (hn : 46 ≤ n) : 2 ^ (B (n-42)-1) ≤ h n := by
  let : NeZero n := ⟨by omega⟩
  exact build (by omega) (by omega)

omit [NeZero n] in
theorem lower (hn : 46 ≤ n) : central n / 2^43 ≤ bits (h n) := by
  have hs := shift (n-42) 42
  rw [show n-42+42=n by omega] at hs
  have h3 : n-42 ≤ B (n-42) := by
    simpa [B] using Nat.choose_le_middle 1 (n-42)
  have l : B n ≤ (B (n-42)-1) * 2^43 := by norm_num at hs ⊢; omega
  apply le_trans (b:=((B (n-42)-1:ℕ) : ℝ))
  · rw [div_le_iff₀ (by positivity)]
    change (B n : ℝ) ≤ _
    exact_mod_cast l
  have h' : (2 : ℝ) ^ (B (n-42)-1) ≤ (h n : ℝ) := by exact_mod_cast strong hn
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h'

open Filter Asymptotics Real
theorem theta : (fun n => bits (h n)) =Θ[atTop] central := by
  have both : ∀ᶠ n in atTop,
      central n ≤ 2^43 * bits (h n) ∧ bits (h n) < 2 * central n := by
    filter_upwards [eventually_ge_atTop 46, upper_transfer dedekind_limit (c := 2) (by norm_num)] with n hn hu
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (lower hn),
      (div_lt_iff₀ (central_pos n)).mp hu⟩
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [both] with n hw
    have hp := central_pos n
    have hb : 0 ≤ bits (h n) := by linarith [hw.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    exact hw.2.le
  · apply IsBigO.of_bound (2^43 : ℝ)
    filter_upwards [both] with n hw
    have hp := central_pos n
    have hb : 0 ≤ bits (h n) := by linarith [hw.1]
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hb]
    exact hw.1

theorem loglog : residual h =O[atTop] (fun _ => (1:ℝ)) := by
  apply IsBigO.of_bound 45
  filter_upwards [eventually_ge_atTop 46, upper_transfer dedekind_limit (c:=2) (by norm_num)] with n hn u
  have pc := central_pos n
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have ll : central n ≤ 2^43 * bits (h n) := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (lower hn)
  have pb : 0 < bits (h n) := by linarith
  have a := log_le_log pc ll
  have b' := log_le_log pb ((div_lt_iff₀ pc).mp u).le
  rw [log_mul (by positivity) pb.ne', log_pow] at a
  rw [log_mul (by positivity) pc.ne'] at b'
  norm_num at a
  obtain ⟨q, s⟩ := central_log n (by omega)
  simp only [Real.norm_eq_abs,abs_one,mul_one]
  change |log (bits (h n)) / log 2 - ((n:ℝ) - log n / log 2 / 2)| ≤ 45
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem neon :
    (∀ n : ℕ, 46 ≤ n →
       (n.choose (n / 2) : ℝ) / 2^43 ≤ Real.log (h n) / Real.log 2) ∧
    ((fun n => Real.log (h n) / Real.log 2) =Θ[atTop] (fun n => (n.choose (n / 2) : ℝ))) ∧
    ((fun n => Real.log (Real.log (h n) / Real.log 2) / Real.log 2 -
      ((n:ℝ) - (Real.log n / Real.log 2) / 2)) =O[atTop] (fun _ => (1:ℝ))) :=
  ⟨fun _ hn => lower hn, theta, loglog⟩
#print axioms neon
end N
