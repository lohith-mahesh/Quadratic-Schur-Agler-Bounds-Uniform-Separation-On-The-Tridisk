import Tridisk.FreeCoordinate.FourContactUnitContacts
import Tridisk.FreeCoordinate.PeakAngularDerivative

/-! Angular variations of a quadratic with arbitrary complex coefficients.
The same finite exponential series computes all of its derivatives. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.PinnedDual
open scoped BigOperators ComplexConjugate

noncomputable def angularRate (v : Fin 3 → ℝ) (m : Fin 10) : ℂ :=
  (∑ j, (v j : ℂ) * (exponent m j : ℂ)) * I

noncomputable def angularJetCurve (c : Fin 20 → ℝ) (z : Fin 3 → ℂ)
    (v : Fin 3 → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m, complexCoefficient c m * pointMonomial z m * (angularRate v m) ^ n *
    exp (angularRate v m * (t : ℂ))

theorem angularJetCurve_derivative (c : Fin 20 → ℝ) (z : Fin 3 → ℂ)
    (v : Fin 3 → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (angularJetCurve c z v n) (angularJetCurve c z v (n+1) t) t := by
  unfold angularJetCurve
  apply HasDerivAt.sum
  intro m _
  let w := angularRate v m
  let a := complexCoefficient c m * pointMonomial z m * w ^ n
  have h := (((hasDerivAt_id (t : ℂ)).const_mul w).cexp.const_mul a).comp_ofReal
  simpa only [a, w, id_eq, pow_succ, mul_one, mul_assoc, mul_comm (exp _)] using h

theorem rotated_monomial (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) (m : Fin 10) :
    pointMonomial (angularRotate z v t) m =
      pointMonomial z m * exp (angularRate v m * (t : ℂ)) := by
  have he : angularRate v m * (t : ℂ) =
      (exponent m 0 : ℂ) * ((v 0 : ℂ) * I * (t : ℂ)) +
      (exponent m 1 : ℂ) * ((v 1 : ℂ) * I * (t : ℂ)) +
      (exponent m 2 : ℂ) * ((v 2 : ℂ) * I * (t : ℂ)) := by
    simp only [angularRate, Fin.sum_univ_three]
    ring
  rw [he, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_nat_mul]
  simp only [pointMonomial, angularRotate, mul_pow]
  ring

theorem angularJetCurve_eval (c : Fin 20 → ℝ) (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) :
    angularJetCurve c z v 0 t = evalQuadratic c (angularRotate z v t) := by
  simp only [angularJetCurve, evalQuadratic, rotated_monomial, pow_zero, mul_one, mul_assoc]

theorem angularJetCurve_shift (c : Fin 20 → ℝ) (z : Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (n : ℕ) (t : ℝ) :
    angularJetCurve c z v n t = angularJetCurve c (angularRotate z v t) v n 0 := by
  simp only [angularJetCurve, rotated_monomial, ofReal_zero, mul_zero, exp_zero, mul_one]
  exact Finset.sum_congr rfl fun _ _ => by ring

noncomputable def angularSecond (c : Fin 20 → ℝ) (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) : ℝ :=
  let p := angularJetCurve c z v 0 0
  let g := angularJetCurve c z v 1 0
  let j := angularJetCurve c z v 2 0
  2 * (conj g * g + conj p * j).re

theorem angularSquaredNorm_second (c : Fin 20 → ℝ) (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun θ => Complex.normSq (angularJetCurve c z v 0 θ)))
      (angularSecond c (angularRotate z v t) v) t := by
  have h := derivative_normSq_second_hasDerivAt
    (angularJetCurve_derivative c z v 0) (angularJetCurve_derivative c z v 1 t)
  change HasDerivAt _ (2 * (conj (angularJetCurve c z v 1 t) * angularJetCurve c z v 1 t +
    conj (angularJetCurve c z v 0 t) * angularJetCurve c z v 2 t).re) t at h
  rw [angularJetCurve_shift c z v 0 t, angularJetCurve_shift c z v 1 t,
    angularJetCurve_shift c z v 2 t] at h
  exact h

end Tridisk.FreeCoordinate.FourContact
