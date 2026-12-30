import Tridisk.FreeCoordinate.FourContactPeakBoxes
import Tridisk.FreeCoordinate.FourContactAngularBaseline

/-! The base squared modulus is invariant under the contact symmetries.
Its angular curvature transports by an isometric sign/permutation of
directions, so the small-tilt estimate works on the entire B.1 orbit box. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.PinnedDual
open scoped ComplexConjugate BigOperators

theorem orbitAction_unit (s : Fin 4) (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j‖ = 1)
    (i : Fin 3) : ‖orbitAction s p i‖ = 1 := by
  fin_cases s <;> fin_cases i <;> simp [orbitAction, hp]

private theorem conj_exp_angle (v t : ℝ) :
    conj (exp ((v : ℂ) * I * (t : ℂ))) = exp (((-v : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_neg]
  ring

theorem angularRotate_orbit (s : Fin 4) (p : Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) :
    angularRotate (orbitAction s p) (orbitDirection s v) t =
      orbitAction s (angularRotate p v t) := by
  funext j
  fin_cases s <;> fin_cases j <;>
    simp [orbitAction, orbitDirection, angularRotate, conj_exp_angle, map_mul, neg_mul]

theorem base_normSq_orbit (s : Fin 4) (p : Fin 3 → ℂ) :
    Complex.normSq (evalQuadratic baseCoefficient (orbitAction s p)) =
      Complex.normSq (evalQuadratic baseCoefficient p) := by
  rw [base_eval, base_eval]
  fin_cases s <;> simp [orbitAction, manuscriptPinned_swap_negate, manuscriptPinned_conj,
    Complex.normSq_div, Complex.normSq_conj]

theorem angularSecond_base_orbit (s : Fin 4) (p : Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    angularSecond baseCoefficient (orbitAction s p) (orbitDirection s v) =
      angularSecond baseCoefficient p v := by
  have he :
      (fun t => Complex.normSq (angularJetCurve baseCoefficient (orbitAction s p) (orbitDirection s v) 0 t)) =
      (fun t => Complex.normSq (angularJetCurve baseCoefficient p v 0 t)) := by
    funext t
    rw [angularJetCurve_eval, angularJetCurve_eval, angularRotate_orbit, base_normSq_orbit]
  have ha := (angularSquaredNorm_second baseCoefficient (orbitAction s p) (orbitDirection s v) 0).deriv
  have hb := (angularSquaredNorm_second baseCoefficient p v 0).deriv
  rw [he] at ha
  have hzero (p : Fin 3 → ℂ) (v : Fin 3 → ℝ) : angularRotate p v 0 = p := by
    funext j; simp [angularRotate]
  rw [hzero] at ha hb
  exact ha.symm.trans hb

end Tridisk.FreeCoordinate.FourContact
