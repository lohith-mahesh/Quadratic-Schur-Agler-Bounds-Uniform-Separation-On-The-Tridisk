import Tridisk.ContactGeometry.LocalRigidity
import Tridisk.ContactGeometry.LocalCoefficientCoordinates

/-! The quantitative estimate in symmetric matrix coordinates. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal

/-- The quantitative collar in the real-square, real supporting gauge. -/
theorem pinned_local_rigidity_real_square (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hR : ∀ i, (A i i).im = 0)
    (hg : (supportingFunctional (quadraticPolynomial A)).re = equilateralSize)
    (hD : 0 < chartDistance (equilateralDifference c l A))
    (hsmall : chartDistance (equilateralDifference c l A) ≤ 1/10^15) :
    let p := C c+linearComponent l+quadraticPolynomial A
    (pinnedNorm 2 p).toReal < gamma*(polydiskNorm p).toReal := by
  let a := equilateralDifference c l A
  have he : equilateralPolynomial+chartQuadratic a = quadraticPolynomial A :=
    equilateralDifference_quadratic c l A hA hR
  have hz : (supportingFunctional (chartQuadratic a)).re = 0 := by
    rw [← he, supportingFunctional_add, supportingFunctional_norming, Complex.add_re,
      Complex.ofReal_re] at hg
    linarith only [hg]
  have href : (modelChartValue a).re = 0 := by
    rw [← chart_quadratic_functional, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, hz,
      mul_zero, zero_mul, sub_zero]
  simpa only [a,equilateralDifference_polynomial c l A hA hR] using
    (pinned_chart_local_rigidity a href hD hsmall)

end Tridisk.ContactGeometry
