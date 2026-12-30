import Tridisk.Homogeneous.SupportingFunctional

/-! Positive rescaling to the equilateral supporting gauge, after
coordinate phases have made the square coefficients real. -/

namespace Tridisk.ContactGeometry

noncomputable def localGaugeScale (q : Polynomial 3) : ℝ :=
  equilateralSize/(supportingFunctional q).re

theorem localGaugeScale_pos {q : Polynomial 3} (hq : 0 < (supportingFunctional q).re) :
    0 < localGaugeScale q := div_pos equilateralSize_pos hq

theorem localGaugeScale_normalizes {q : Polynomial 3} (hq : 0 < (supportingFunctional q).re) :
    (supportingFunctional (((localGaugeScale q : ℝ) : ℂ) • q)).re = equilateralSize := by
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,supportingFunctional_C_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,localGaugeScale]
  exact div_mul_cancel₀ _ hq.ne'

theorem localGaugeScale_equilateral : localGaugeScale equilateralPolynomial = 1 := by
  rw [localGaugeScale,supportingFunctional_norming,Complex.ofReal_re,div_self equilateralSize_pos.ne']

end Tridisk.ContactGeometry
