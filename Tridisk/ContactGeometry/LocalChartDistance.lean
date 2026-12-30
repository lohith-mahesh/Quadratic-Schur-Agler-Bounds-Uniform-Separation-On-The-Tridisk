import Tridisk.ContactGeometry.LocalScalarChart

/-! Ordinary coefficient chart algebra and its Euclidean distance. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial

noncomputable def chartDistance (h : Fin 17 → ℝ) : ℝ :=
  Real.sqrt (∑ j, (h j)^2)

theorem chartCoefficient_add (a b : Fin 17 → ℝ) (j : Fin 10) :
    chartCoefficient (a+b) j = chartCoefficient a j+chartCoefficient b j := by
  fin_cases j <;> simp [chartCoefficient] <;> ring

theorem contactPolynomial_add (a b : Fin 17 → ℝ) :
    contactPolynomial (a+b) = contactPolynomial a+contactPolynomial b := by
  simp [contactPolynomial_eq_coeff_sum, chartCoefficient_add, add_smul, sum_add_distrib]

theorem modelChartValue_add (a b : Fin 17 → ℝ) :
    modelChartValue (a+b) = modelChartValue a+modelChartValue b := by
  simp only [modelChartValue_six, chartCoefficient_add]
  ring

theorem chartDistance_nonneg (p : Fin 17 → ℝ) : 0 ≤ chartDistance p :=
  Real.sqrt_nonneg _

theorem chartDistance_triangle (a b : Fin 17 → ℝ) :
    chartDistance (a+b) ≤ chartDistance a+chartDistance b := by
  let e := (EuclideanSpace.equiv (Fin 17) ℝ).symm
  have h (x : Fin 17 → ℝ) : ‖e x‖ = chartDistance x := by
    rw [EuclideanSpace.norm_eq]
    simp [chartDistance, e, Real.norm_eq_abs, sq_abs]
  simpa only [← h, map_add] using norm_add_le (e a) (e b)

theorem chartDistance_reverse (a b : Fin 17 → ℝ) :
    chartDistance a ≤ chartDistance (a+b)+chartDistance b := by
  have h := chartDistance_triangle (a+b) (-b)
  have h' : chartDistance (-b) = chartDistance b := by simp [chartDistance]
  simpa [h'] using h

end Tridisk.ContactGeometry
