import Tridisk.FreeCoordinate.FourContactComparison
import Tridisk.FreeCoordinate.FourContactExteriorTransfer

/-! The small-tilt coefficient error is below the strict B.1 threshold
margin. No separate scalar grid is needed for the new witness. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.BernsteinCube

theorem transfer_scale_pos : 0 < baselineScale := by norm_num [baselineScale, transferNumerator, transferScale]

theorem transfer_threshold_margin :
    baselineScale ^ 2 * ((fourThresholdNum : ℝ) / fourThresholdDen / 1000000) <
      (1 - (1 : ℝ) / 10 ^ 15) ^ 2 := by
  norm_num [baselineScale, transferNumerator, transferScale, fourThresholdNum, fourThresholdDen]

theorem exact_lt_one_below_base_threshold (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j‖ = 1)
    (hb : ¬ AboveBaseThreshold (p 0) (p 1) (p 2)) :
    ‖evalQuadratic exactCoefficient p‖ < 1 := by
  let B := FreeCoordinate.pinnedValue (manuscriptCoefficients 22) (p 0) (p 1) (p 2)
  have hs : ‖B‖ ^ 2 ≤ (fourThresholdNum : ℝ) / fourThresholdDen := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (lt_of_not_ge hb).le
  have hsq : ‖evalQuadratic scaledBaseCoefficient p‖ ^ 2 <
      (1 - (1 : ℝ) / 10 ^ 15) ^ 2 := by
    rw [scaled_base_eval, base_eval, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos transfer_scale_pos]
    change (baselineScale * (‖B‖ / ‖(1000 : ℂ)‖)) ^ 2 < _
    have hnorm : ‖(1000 : ℂ)‖ = (1000 : ℝ) := by norm_num
    rw [hnorm]
    calc
      _ = baselineScale ^ 2 * (‖B‖ ^ 2 / 1000000) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hs (by norm_num)) (sq_nonneg _)
      _ < _ := transfer_threshold_margin
  have hnamed : ‖evalQuadratic scaledBaseCoefficient p‖ < 1 - (1 : ℝ) / 10 ^ 15 := by
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ (by norm_num) h 2)
  have hsmall := (evaluation_coefficient_distance exactCoefficient scaledBaseCoefficient p hp).trans_lt
    scaledBaseCoefficient_error
  have h := norm_add_le (evalQuadratic exactCoefficient p - evalQuadratic scaledBaseCoefficient p)
    (evalQuadratic scaledBaseCoefficient p)
  rw [sub_add_cancel] at h
  linarith only [hsmall, hnamed, h]

theorem exact_exterior_bound_of_base_certificate
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j‖ = 1)
    (hout : ¬ InBaseContactOrbit (p 0) (p 1) (p 2)) :
    ‖evalQuadratic exactCoefficient p‖ < 1 := by
  apply exact_lt_one_below_base_threshold p hp
  intro hh
  exact hout (above_threshold_orbit_of_certified hc _ _ _ (hp 0) (hp 1) (hp 2) hh)

end Tridisk.FreeCoordinate.FourContact
