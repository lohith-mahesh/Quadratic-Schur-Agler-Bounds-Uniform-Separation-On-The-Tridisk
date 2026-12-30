import Tridisk.ContactGeometry.PolynomialContactChart

/-! Ordinary coefficients in the real-square contact chart, and the
equilateral supporting moments on its nonconstant monomials. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset

noncomputable def chartCoefficient (a : Fin 17 → ℝ) : Fin 10 → ℂ :=
  ![a 0+Complex.I*a 10, a 1+Complex.I*a 11, a 2+Complex.I*a 12, a 3+Complex.I*a 13,
    a 4, a 5, a 6, a 7+Complex.I*a 14, a 8+Complex.I*a 15, a 9+Complex.I*a 16]

theorem chart_coefficient_sum_sq (a : Fin 17 → ℝ) :
    ∑ i, ‖chartCoefficient a i‖^2 = ∑ j, (a j)^2 := by
  simp [Fin.sum_univ_succ, chartCoefficient, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

theorem contactPolynomial_eq_coeff_sum (a : Fin 17 → ℝ) :
    contactPolynomial a = ∑ j, chartCoefficient a j • contactMonomial j := by
  simp [contactPolynomial, chartCoefficient, contactPolynomialBasis, contactMonomial,
    Fin.sum_univ_succ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

noncomputable def modelMoment : Fin 9 → ℂ :=
  ![0, 0, 0, 1, 1, 1, -1/2, -1/2, -1/2]

noncomputable def modelChartValue (a : Fin 17 → ℝ) : ℂ :=
  ∑ j : Fin 9, chartCoefficient a j.succ * modelMoment j

theorem modelChartValue_six (a : Fin 17 → ℝ) :
    modelChartValue a = chartCoefficient a 4+chartCoefficient a 5+chartCoefficient a 6 -
      (chartCoefficient a 7+chartCoefficient a 8+chartCoefficient a 9)/2 := by
  simp [modelChartValue, modelMoment, Fin.sum_univ_succ]
  ring

end Tridisk.ContactGeometry
