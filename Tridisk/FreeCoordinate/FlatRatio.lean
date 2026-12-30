import Tridisk.FreeCoordinate.PlanarWitness
import Tridisk.FreeCoordinate.FlatContactHessian

/-! Quantitative free-coordinate violation at the flat parameter. The
scalar bound is supplied by global contact localization and the local defect. -/

namespace Tridisk.FreeCoordinate

open scoped ENNReal

theorem flatParameter_bounds : (24236 : ℝ) / 1000 < (flatParameter : ℝ) ∧
    (flatParameter : ℝ) < 24237 / 1000 := by norm_num [flatParameter]

theorem flat_candidate_eval :
    MvPolynomial.eval ![1, -1, -1, 1] (freeFamily (flatParameter : ℝ)) =
      (((978 + (flatParameter : ℝ)) / 1000 : ℝ) : ℂ) := by
  rw [eval_freeFamily]
  push_cast
  ring

theorem flat_free_ratio_of_scalar_bound
    (hs : polydiskNorm (freeFamily (flatParameter : ℝ)) ≤
      ENNReal.ofReal ((978 + (flatParameter : ℝ)) / 1000)) :
    ENNReal.ofReal (1241 / 1000) * polydiskNorm (freeFamily (flatParameter : ℝ)) <
      schurAglerNorm (freeFamily (flatParameter : ℝ)) := by
  have hsqrt : (1732 : ℝ) / 1000 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  calc
    _ ≤ ENNReal.ofReal (1241 / 1000) * ENNReal.ofReal ((978 + (flatParameter : ℝ)) / 1000) :=
      mul_le_mul_left' hs _
    _ < ENNReal.ofReal ((1817 / 2 + (flatParameter : ℝ) + 180 * Real.sqrt 3) / 1000) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1241 / 1000)]
      apply ENNReal.ofReal_lt_ofReal_iff'.mpr
      constructor <;> linarith only [hsqrt, flatParameter_bounds.1, flatParameter_bounds.2]
    _ ≤ _ := freeFamily_operator_lower _

end Tridisk.FreeCoordinate
