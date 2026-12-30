import Tridisk.FreeCoordinate.FourContactLocalization

/-! A replay witness bounds the squared modulus throughout the exterior
of the retained rectangle, not only at potential maximizers. -/
namespace Tridisk.FreeCoordinate

open Certificates.BernsteinCube

theorem chart_normSq_strict_exterior
    (r s t : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hout : ¬ (fourContactRectangle r s t).contains u)
    (hc : OutsideWitness (fourContactRectangle r s t) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s t))) :
    Complex.normSq (pinnedValue (manuscriptCoefficients 22)
      (chart r (u 0)) (chart s (u 1)) (chart t (u 2))) <
    (fourThresholdNum : ℝ) / fourThresholdDen := by
  rcases hc u RationalBox.unit_ordered hu with hloc | hp
  · exact (hout (by simpa using hloc)).elim
  change 0 < value (coefficients (rationalDefect (manuscriptCoefficients 22)
    fourThresholdNum fourThresholdDen r s t)) (u 0) (u 1) (u 2) at hp
  rw [value_coefficients, powerValue_rationalDefect] at hp
  have hscale : 0 < (1 + u 0 ^ 2) ^ 2 * (1 + u 1 ^ 2) ^ 2 * (1 + u 2 ^ 2) ^ 2 := by positivity
  have hp' := pos_of_mul_pos_right hp (by norm_num : (0 : ℝ) ≤ 1728)
  have h := pos_of_mul_pos_left hp' hscale.le
  apply (lt_div_iff₀ (by norm_num [fourThresholdDen])).2
  linarith only [h]

end Tridisk.FreeCoordinate

