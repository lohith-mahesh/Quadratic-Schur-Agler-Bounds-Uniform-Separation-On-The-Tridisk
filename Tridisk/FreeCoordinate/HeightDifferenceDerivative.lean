import Tridisk.FreeCoordinate.HeightJacobianCertificate
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The certified height matrix is the derivative of the squared contact
height differences in the selected real coefficient directions. -/

namespace Tridisk.FreeCoordinate

open scoped ComplexConjugate

private theorem affine_normSq_derivative (p q : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq (p+(t : ℂ)*q))
      (2*(conj p*q).re) 0 := by
  have hre : HasDerivAt (fun t : ℝ => p.re+t*q.re) q.re 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const q.re).const_add p.re)
  have him : HasDerivAt (fun t : ℝ => p.im+t*q.im) q.im 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const q.im).const_add p.im)
  convert (hre.pow 2).add (him.pow 2) using 1
  · funext t
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im, pow_two]
  · simp [Complex.mul_re]
    ring

theorem selectedHeightJacobian_hasDerivAt (x : Fin 3 → ℂ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ =>
      Complex.normSq (peakDatumValue (heightContact x i.succ) +
        (t : ℂ)*heightVariation (heightContact x i.succ) j) -
      Complex.normSq (peakDatumValue (heightContact x i.castSucc) +
        (t : ℂ)*heightVariation (heightContact x i.castSucc) j))
      (selectedHeightJacobian x i j) 0 := by
  rw [selectedHeightJacobian_apply]
  have h (a b : ℂ) : (2*conj a*b).re = 2*(conj a*b).re := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  simp_rw [h]
  exact (affine_normSq_derivative _ _).sub (affine_normSq_derivative _ _)

end Tridisk.FreeCoordinate
