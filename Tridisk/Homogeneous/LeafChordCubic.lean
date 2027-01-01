import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact cubic maximum in the pendant-coordinate chord estimate. -/

namespace Tridisk

open Real

/-- Exact cubic bound attained at the stationary ratio in the leaf profile. -/
theorem leaf_chord_cubic_bound {x : ℝ} (hx : 0 ≤ x) :
    (7 * x - 4 * x ^ 3 - 3) / 4 ≤ (7 * sqrt 21 - 27) / 36 := by
  let z := sqrt 21 / 6
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z ^ 2 = 7 / 12 := by
    dsimp [z]
    nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
  have hm : 7 * z - 4 * z ^ 3 - (7 * x - 4 * x ^ 3) = 4 * (x - z) ^ 2 * (x + 2 * z) := by
    linear_combination 12 * (x - z) * hz2
  have hn : 0 ≤ 4 * (x - z) ^ 2 * (x + 2 * z) := by positivity
  have ho : (7 * z - 4 * z ^ 3 - 3) / 4 = (7 * sqrt 21 - 27) / 36 := by
    have hzz : sqrt 21 = 6 * z := by dsimp [z]; ring
    rw [hzz]
    linear_combination -z * hz2
  linarith only [hm, hn, ho]

end Tridisk

