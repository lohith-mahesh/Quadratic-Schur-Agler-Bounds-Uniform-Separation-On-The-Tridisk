import Tridisk.FiniteMoments.SpectralGrid
import Tridisk.Homogeneous.QuadraticLowerBound

/-! # Exact three-point-radius equilateral grid lower bound -/

namespace Tridisk.FiniteMoments.Grid

open scoped ENNReal

private theorem equilateral_nilpotent : JointlyNilpotent equilateralTuple 2 := by
  intro l hl
  obtain _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ := l <;> simp at hl
  simp only [List.map_cons, List.prod_cons, ← mul_assoc, equilateralTuple, varopoulosTuple,
    varopoulosFinite_triple, zero_mul]

/-- The manuscript's numeric lower test, proved using a slightly stronger
quantitative lower bound from the same equilateral nilpotent tuple. -/
theorem equilateral_grid_lower :
    ENNReal.ofReal (Real.sqrt
      ((1-1/10^12)*(3*(alpha+1))^2 + (1/10^12)/4 * (3*alpha^2+12))) ≤
      spectralGridNorm 3 (1/2^19) equilateralPolynomial := by
  have hdeg : equilateralPolynomial.totalDegree ≤ 2 := quadraticPolynomial_totalDegree_le _
  have hcoef := nilpotent_norm_le_finiteCoefficientTest 2 equilateralPolynomial equilateralTuple
    equilateral_nilpotent
  rw [equilateralPolynomial, equilateral_evaluation_norm, equilateralPair_pos alpha
    (by linarith only [alpha_bounds.1])] at hcoef
  have hg := (quantitative_spectral_grid 2 (by decide) equilateralPolynomial hdeg (1/2^19)
    (by norm_num) (by norm_num) (by norm_num)).1
  refine le_trans ?_ ((mul_le_mul_left' hcoef _).trans hg)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have h3 : 0 ≤ 3*(alpha+1) := by linarith only [alpha_bounds.1]
  have ht : 0 ≤ (1 - 256*(3 : ℝ)^4*(1/2^19)^3) := by norm_num
  have he : Real.sqrt (1 - 256*(3 : ℝ)^4*(1/2^19)^3) * (3*(alpha+1)) =
      Real.sqrt ((1 - 256*(3 : ℝ)^4*(1/2^19)^3) * (3*(alpha+1))^2) := by
    rw [Real.sqrt_mul ht, Real.sqrt_sq h3]
  change _ ≤ ENNReal.ofReal (Real.sqrt (1 - 256*(3 : ℝ)^4*(1/2^19)^3) * (3*(alpha+1)))
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hα : 0 ≤ alpha := by linarith only [alpha_bounds.1]
  have hα' : 0 ≤ alpha^2 := sq_nonneg _
  norm_num
  nlinarith

end Tridisk.FiniteMoments.Grid
