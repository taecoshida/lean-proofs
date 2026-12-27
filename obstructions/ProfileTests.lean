import WeightCheck

/-! Kernel-certified rejection of the three normalized shapes. -/
namespace PteEleven
open Tables LargePrimes

theorem check19 (u v w a b c : ZMod 19) : 22 < weight (model u v w a b c 1) := by
  have h := List.all_eq_true.mp even19 u.val (List.mem_range.mpr (ZMod.val_lt u))
  have h' := List.all_eq_true.mp h v.val (List.mem_range.mpr (ZMod.val_lt v))
  have k := List.all_eq_true.mp odd19 a.val (List.mem_range.mpr (ZMod.val_lt a))
  have k' := List.all_eq_true.mp k b.val (List.mem_range.mpr (ZMod.val_lt b))
  exact reject _ _ _ _ _ _ _ (by decide) (List.all_eq_true.mp h' w.val (List.mem_range.mpr (ZMod.val_lt w)))
    (List.all_eq_true.mp k' c.val (List.mem_range.mpr (ZMod.val_lt c)))

theorem check17 (u v a b : ZMod 17) : 22 < weight (model u v 0 a b 1 0) := by
  have h := List.all_eq_true.mp even17 u.val (List.mem_range.mpr (ZMod.val_lt u))
  have k := List.all_eq_true.mp odd17 a.val (List.mem_range.mpr (ZMod.val_lt a))
  exact reject _ _ _ _ _ _ _ (by decide) (List.all_eq_true.mp h v.val (List.mem_range.mpr (ZMod.val_lt v)))
    (List.all_eq_true.mp k b.val (List.mem_range.mpr (ZMod.val_lt b)))

theorem check13 (u : ZMod 13) : 22 < weight (model u 0 0 1 0 0 0) := by
  rw [← full_value _ _ _ _ _ (by decide)]
  exact of_decide_eq_true (List.all_eq_true.mp linear13 u.val (List.mem_range.mpr (ZMod.val_lt u)))

end PteEleven
#print axioms PteEleven.check19
