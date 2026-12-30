import Tridisk.FreeCoordinate.MovingContactJets
import Tridisk.FreeCoordinate.SchurVelocity

/-! The solution of the linearized stationarity system is exactly the
velocity used by the Schur replay, for any actual differentiable stationary
angle path with the indicated coefficient derivative. -/

namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open Complex SchurJetEnclosures SchurVelocity
open scoped BigOperators ComplexConjugate Matrix Topology

private theorem stationary_coefficients_eq : originalContactCoefficients = coefficients := by
  funext j
  fin_cases j <;> norm_num [originalContactCoefficients, coefficients, coefficientNumerator]

private theorem first_moment (a : Fin 10 → ℂ) (z : Fin 3 → ℂ) (i : Fin 3) :
    first a (contactJetMonomial z) i = I * contactJetMoment a z i := by
  simp only [first, value, angularMonomial, contactJetMoment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem second_moment (a : Fin 10 → ℂ) (z : Fin 3 → ℂ) (i j : Fin 3) :
    second a (contactJetMonomial z) i j = I * (I * contactJetMoment (contactJetWeighted a i) z j) := by
  simp only [second, value, angularMonomial, contactJetMoment, contactJetWeighted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem angularHessian_eq_contactJetAngularHessian (z : Fin 3 → ℂ) (i j : Fin 3) :
    angularHessian (contactJetMonomial z) i j =
      contactJetAngularHessian originalContactCoefficients z i j := by
  simp [angularHessian, contactJetAngularHessian, stationary_coefficients_eq,
    first_moment, second_moment, value, contactJetPolynomial,
    Complex.mul_re, Complex.mul_im, Complex.add_re]
  ring

theorem angularSource_eq_gradientVariation (h : Fin 10 → ℂ) (z : Fin 3 → ℂ) (i : Fin 3) :
    angularSource h (contactJetMonomial z) i =
      -contactJetGradientVariation originalContactCoefficients h z i := by
  simp [angularSource, contactJetGradientVariation, stationary_coefficients_eq,
    first_moment, value, contactJetPolynomial, add_comm]

theorem stationaryContact_velocity_eq (x : Fin 3 → ℂ) (k : Fin 4)
    {a : ℝ → Fin 10 → ℂ} {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha0 : a 0 = originalContactCoefficients)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (direction (heightSolution x) j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (hs : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ),
      2 * (conj (contactJetPolynomial (a t) (movingContact (heightContact x k) θ t)) *
        (I * contactJetMoment (a t) (movingContact (heightContact x k) θ t) i)).re = 0)
    (hdet : IsUnit (angularHessian (contactJetMonomial (heightContact x k))).det) :
    ξ = velocity x k := by
  let z := heightContact x k
  let H := angularHessian (contactJetMonomial z)
  let g := angularSource (direction (heightSolution x)) (contactJetMonomial z)
  have hv : H *ᵥ ξ = g := by
    funext i
    change (∑ j, angularHessian (contactJetMonomial z) i j * ξ j) =
      angularSource (direction (heightSolution x)) (contactJetMonomial z) i
    simp_rw [angularHessian_eq_contactJetAngularHessian, angularSource_eq_gradientVariation]
    simpa only [ha0] using stationaryContact_angularVelocity z ha hzero hθ i (hs i)
  have hh := congrArg (fun b => H⁻¹ *ᵥ b) hv
  change H⁻¹ *ᵥ (H *ᵥ ξ) = H⁻¹ *ᵥ g at hh
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec] at hh
  exact hh

theorem certifiedAngularHessian_det_isUnit {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses S t) (k : Fin 4) :
    IsUnit (angularHessian (contactJetMonomial (heightContact (canonicalPoint t) k))).det :=
  isUnit_iff_ne_zero.mpr (SchurIntervalMatrices.determinant_ne_zero scale_pos
    (angularHessianBox_sound (contactMonomials_sound (baseBoxes_sound ht) k)) (angularPivot k))

end Tridisk.FreeCoordinate.SchurDerivativeReplay
