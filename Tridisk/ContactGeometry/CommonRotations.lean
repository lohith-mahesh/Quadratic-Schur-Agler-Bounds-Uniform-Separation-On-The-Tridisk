import Tridisk.Certificates.ContactMinorData
import Mathlib.Analysis.Complex.Basic

/-! The common eighth-root rotations cancel the constant and linear
contributions to the contact average exactly. -/

namespace Tridisk.ContactGeometry

open Tridisk.Certificates
open Tridisk.Certificates.ContactMinor
open Finset

noncomputable def eightPhase (k : Fin 8) : ℂ := evalPair exactParameters (rotation k)

private theorem halfSqrtTwo_sq : ((Real.sqrt 2)/2)^2 = (1/2 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem eightPhase_normSq (k : Fin 8) : Complex.normSq (eightPhase k) = 1 := by
  have hh : (exactParameters 2)^2 = (1/2 : ℝ) := halfSqrtTwo_sq
  fin_cases k <;>
    norm_num [eightPhase, evalPair, rotation, pair, integer, IntervalExpr.eval, halfSqrt2,
      Complex.normSq_apply, pow_two] <;>
    nlinarith only [hh]

theorem eightPhase_norm (k : Fin 8) : ‖eightPhase k‖ = 1 := by
  have h := eightPhase_normSq k
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (eightPhase k)]

theorem eightPhase_sum : ∑ k, star (eightPhase k) = 0 := by
  apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ, eightPhase, evalPair, rotation, pair, integer,
      IntervalExpr.eval, halfSqrt2, exactParameters, Complex.add_re, Complex.add_im] <;> ring

theorem eightPhase_sq_sum : ∑ k, (star (eightPhase k))^2 = 0 := by
  apply Complex.ext <;>
    norm_num [Fin.sum_univ_succ, eightPhase, evalPair, rotation, pair, integer,
      IntervalExpr.eval, halfSqrt2, exactParameters, Complex.add_re, Complex.add_im,
      pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem common_phase_average (a b c : ℂ) :
    ∑ k, (a*(star (eightPhase k))^2 + b*star (eightPhase k) + c).re = 8*c.re := by
  rw [← Complex.re_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    eightPhase_sq_sum, eightPhase_sum]
  simp [Complex.mul_re]

end Tridisk.ContactGeometry
