import Tridisk.FreeCoordinate.FourContactAngular
import Tridisk.FreeCoordinate.FourContactComparison

/-! Identify the arbitrary-coefficient angular calculus with the checked
real baseline profile used by Appendix B.1. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.PinnedDual
open scoped ComplexConjugate BigOperators

theorem angularJetCurve_base (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) :
    angularJetCurve baseCoefficient z v 0 t = angularCurve z v 0 t := by
  rw [angularJetCurve_eval, base_eval, angularCurve_agrees_with_rotated_polynomial]
  rfl

theorem angularSecond_base (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    angularSecond baseCoefficient z v = qform (angularMatrix z) v := by
  have hIt : iteratedDeriv 2 (fun t => Complex.normSq (angularJetCurve baseCoefficient z v 0 t)) 0 =
      angularSecond baseCoefficient z v := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    have h := (angularSquaredNorm_second baseCoefficient z v 0).deriv
    have hzero : angularRotate z v 0 = z := by
      funext j
      simp [angularRotate]
    simpa only [hzero] using h
  rw [show (fun t => Complex.normSq (angularJetCurve baseCoefficient z v 0 t)) =
      (fun t => Complex.normSq (angularCurve z v 0 t)) from funext fun t => by rw [angularJetCurve_base]] at hIt
  rw [angularCurve_second_eq_matrix] at hIt
  exact hIt.symm

end Tridisk.FreeCoordinate.FourContact
