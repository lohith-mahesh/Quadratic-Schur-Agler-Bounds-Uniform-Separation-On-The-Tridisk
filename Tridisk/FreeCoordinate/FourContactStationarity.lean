import Tridisk.FreeCoordinate.FourContactGeometrySupport
import Tridisk.FreeCoordinate.FourContactAngular
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The first derivative at a unit contact vanishes for every competitor
in the scalar unit ball that agrees at that contact. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

noncomputable def axisDirection (d : Fin 3) : Fin 3 → ℝ := Pi.single d 1

theorem angularRate_axis (d : Fin 3) (m : Fin 10) :
    angularRate (axisDirection d) m = (exponent m d : ℂ) * I := by
  unfold angularRate
  rw [Finset.sum_eq_single d]
  · simp [axisDirection]
  · intro j _ hj; simp [axisDirection, Pi.single_apply, hj]
  · simp

theorem angularJetCurve_axis_at_zero (c : Fin 20 → ℝ) (z : Fin 3 → ℂ) (d : Fin 3) :
    angularJetCurve c z (axisDirection d) 1 0 = I * evalMonomialVariation c z d := by
  simp only [angularJetCurve, evalMonomialVariation, angularRate_axis, ofReal_zero,
    mul_zero, exp_zero, mul_one, pow_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem angularRotate_unit (z : Fin 3 → ℂ) (hz : ∀ j, ‖z j‖ = 1) (v : Fin 3 → ℝ)
    (t : ℝ) (j : Fin 3) : ‖angularRotate z v t j‖ = 1 := by
  simp [angularRotate, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im, hz]

theorem unit_contact_stationary (c : Fin 20 → ℝ) (s : Fin 4)
    (h : ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) → ‖evalQuadratic c p‖ ≤ 1)
    (hcontact : evalQuadratic c (pointValue s) = phaseValue s) (d : Fin 3) :
    angularJet c s d = 0 := by
  let f (t : ℝ) := angularJetCurve c (pointValue s) (axisDirection d) 0 t
  have hzero : f 0 = phaseValue s := by
    dsimp only [f]
    rw [angularJetCurve_eval]
    have hrotate : angularRotate (pointValue s) (axisDirection d) 0 = pointValue s := by
      funext j
      simp [angularRotate]
    rwa [hrotate]
  have hmax : IsMaxOn (fun t => normSq (f t)) Set.univ 0 := by
    intro t _
    change Complex.normSq (f t) ≤ Complex.normSq (f 0)
    have hb : ‖f t‖ ≤ 1 := by
      dsimp only [f]
      rw [angularJetCurve_eval]
      exact h _ (angularRotate_unit _ (pointValue_norm s) _ _)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hzero, phaseValue_norm, one_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg (f t)) hb 2
  have hf := derivative_normSq
    (angularJetCurve_derivative c (pointValue s) (axisDirection d) 0 0)
  have hh := hmax.isLocalMax Filter.univ_mem |>.hasDerivAt_eq_zero hf
  change 2 * (conj (f 0) * angularJetCurve c (pointValue s) (axisDirection d) 1 0).re = 0 at hh
  rw [hzero, angularJetCurve_axis_at_zero,
    ← mul_left_comm] at hh
  simp only [Complex.mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hh
  unfold angularJet
  linarith only [hh]

end Tridisk.FreeCoordinate.FourContact
