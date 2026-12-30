import Tridisk.ContactGeometry.RealContactChart

/-! Squared coefficient distance and the squared scalar contact variation
both split into a mean term and a term on the centered plane. -/

namespace Tridisk.ContactGeometry

open Finset

theorem chart_coefficient_energy (r : ℝ) (a : Fin 3 → ℝ) :
    ∑ j, (chartVector r a j)^2 =
      15*(squareMean a)^2 +
        (1+4*(contactSlope r)^2) * (∑ i, (a i - squareMean a)^2) := by
  simp [Fin.sum_univ_succ, chartVector, kernelMixed, squareMean]
  ring

theorem centered_sum (a : Fin 3 → ℝ) : ∑ j, (a j - squareMean a) = 0 := by
  simp [Fin.sum_univ_three, squareMean]
  ring

theorem contact_variation_mean (r : ℝ) (a : Fin 3 → ℝ) (w : ℂ) :
    (∑ j, Complex.normSq (realForm a (kernelMixed r a) (singleExceptional w j))) / 3 =
      Complex.normSq ((w+2)^2) * (squareMean a)^2 +
        Complex.normSq (w^2-1+(contactSlope r : ℂ)*(2*(1-w))) *
          (∑ j, (a j - squareMean a)^2)/3 := by
  simp only [realForm_kernel]
  set u : ℂ := (w+2)^2
  set v : ℂ := w^2-1+(contactSlope r : ℂ)*(2*(1-w))
  simp [Fin.sum_univ_three, squareMean, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end Tridisk.ContactGeometry
