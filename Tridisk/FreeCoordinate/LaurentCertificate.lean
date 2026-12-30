import Tridisk.FreeCoordinate.LaurentMirrorReplay

/-! Exact coefficient comparison for the rational Laurent certificate.
No approximate positive-definiteness check enters the proof. -/

namespace Tridisk.FreeCoordinate

open scoped BigOperators
open Certificates.LaurentSquares

theorem eval_scaledPin (x y z : ℂ) :
    evalCoefficients pinnedExponents scaledPin x y z =
      (100000 : ℂ) * pinnedValue (manuscriptCoefficients 22) x y z := by
  simp only [evalCoefficients, pinnedExponents, scaledPin, pinnedValue, monomial,
    Int.cast_mul, Int.cast_ofNat, Finset.mul_sum]
  congr 1
  ext i
  ring

theorem pinnedValue_norm_lt (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖pinnedValue (manuscriptCoefficients 22) x y z‖ < 1007 := by
  have hnorm := eval_groupedSpectrum_bound hx hy hz scaledPin sosFactor laurentRows
  rw [laurentRows_absSum, ← errorSpectrum_eq_groups] at hnorm
  have h := bound_of_residual_norm hx hy hz pinnedExponents scaledPin squareExponents
    sosFactor 100650000 100700000 3388971436958 hnorm (by norm_num)
  rw [eval_scaledPin, Complex.norm_mul] at h
  norm_num at h
  by_contra! hlarge
  have hscaled : (100700000 : ℝ) ≤
      100000 * ‖pinnedValue (manuscriptCoefficients 22) x y z‖ := by linarith only [hlarge]
  apply not_le_of_gt h
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100700000) hscaled 2
  norm_num at hsq
  exact hsq

theorem pinnedValue_norm_le (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖pinnedValue (manuscriptCoefficients 22) x y z‖ ≤ 1007 :=
  (pinnedValue_norm_lt x y z hx hy hz).le

end Tridisk.FreeCoordinate
