import Tridisk.Certificates.ComposableBernstein
import Tridisk.FreeCoordinate.RationalChartDefect
import Tridisk.FreeCoordinate.ContactSymmetry

/-! Conditional localization bridge for the four isolated-contact rectangles
of Appendix B.1. The arithmetic certificate is a separate obligation. -/

namespace Tridisk.FreeCoordinate

open Certificates.BernsteinCube
open Complex

def rectangle (lower upper : Fin 3 → ℤ) : RationalBox :=
  ⟨fun i => (lower i : ℚ) / 10000, fun i => (upper i : ℚ) / 10000⟩

def fourContactRectangle (r s t : Fin 4) : RationalBox :=
  if r = 1 ∧ s = 1 ∧ t = 3 then rectangle ![7609, 9528, 5939] ![7615, 9535, 5946]
  else if r = 1 ∧ s = 1 ∧ t = 1 then rectangle ![9528, 7609, 5939] ![9535, 7615, 5946]
  else if r = 2 ∧ s = 2 ∧ t = 0 then rectangle ![1353, 237, 2542] ![1359, 243, 2549]
  else if r = 2 ∧ s = 2 ∧ t = 2 then rectangle ![237, 1353, 2542] ![243, 1359, 2549]
  else ⟨fun _ => 2, fun _ => 3⟩

/-- A six-decimal lower threshold for the exact contact-sample squared modulus. -/
def fourThresholdNum : ℤ := 1000808974446

def fourThresholdDen : ℤ := 1000000

theorem fourThreshold_le_sample :
    (fourThresholdNum : ℝ) / fourThresholdDen ≤
      Complex.normSq (pinnedValue (manuscriptCoefficients 22)
        (samplePoint 0) (samplePoint 1) (samplePoint 2)) := by
  rw [normSq_contactSample]
  refine (div_le_div_iff₀ (by norm_num [fourThresholdDen] : (0 : ℝ) < fourThresholdDen)
    (by exact_mod_cast sampleBoundDen_pos : (0 : ℝ) < sampleBoundDen)).mpr ?_
  exact_mod_cast (show fourThresholdNum * sampleBoundDen ≤ sampleBoundNum * fourThresholdDen by decide +kernel)

def fourContactCheck (r s t : Fin 4) : Bool :=
  checkOutside (fourContactRectangle r s t) 40 .first RationalBox.unit
    (coefficientTable (rationalDefect (manuscriptCoefficients 22)
      fourThresholdNum fourThresholdDen r s t))

theorem chart_maximum_localized_of_witness (r s t : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hc : OutsideWitness (fourContactRectangle r s t) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s t)))
    (hm : ‖pinnedValue (manuscriptCoefficients 22) (samplePoint 0) (samplePoint 1) (samplePoint 2)‖ ≤
      ‖pinnedValue (manuscriptCoefficients 22) (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖) :
    (fourContactRectangle r s t).contains u := by
  rcases hc u RationalBox.unit_ordered hu with hloc | hpos
  · simpa using hloc
  · have hnorm : Complex.normSq (pinnedValue (manuscriptCoefficients 22)
        (samplePoint 0) (samplePoint 1) (samplePoint 2)) ≤
      Complex.normSq (pinnedValue (manuscriptCoefficients 22)
        (chart r (u 0)) (chart s (u 1)) (chart t (u 2))) := by
      rw [← Complex.norm_mul_self_eq_normSq, ← Complex.norm_mul_self_eq_normSq]
      exact mul_le_mul hm hm (norm_nonneg _) ((norm_nonneg _).trans hm)
    change 0 < value (coefficients (rationalDefect (manuscriptCoefficients 22)
        fourThresholdNum fourThresholdDen r s t)) (u 0) (u 1) (u 2) at hpos
    rw [value_coefficients, powerValue_rationalDefect] at hpos
    have hden : 0 < (fourThresholdDen : ℝ) := by norm_num [fourThresholdDen]
    have ht := (div_le_iff₀ hden).mp (fourThreshold_le_sample.trans hnorm)
    have hn₀ : (fourThresholdNum : ℝ) - (fourThresholdDen : ℝ) *
        Complex.normSq (pinnedValue (manuscriptCoefficients 22)
          (chart r (u 0)) (chart s (u 1)) (chart t (u 2))) ≤ 0 := by linarith only [ht]
    have hp : 0 ≤ (1 + u 0 ^ 2) ^ 2 * (1 + u 1 ^ 2) ^ 2 * (1 + u 2 ^ 2) ^ 2 := by positivity
    exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg hn₀ hp))) hpos)

theorem chart_maximum_localized_of_certified (r s t : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hc : fourContactCheck r s t = true)
    (hm : ‖pinnedValue (manuscriptCoefficients 22) (samplePoint 0) (samplePoint 1) (samplePoint 2)‖ ≤
      ‖pinnedValue (manuscriptCoefficients 22) (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖) :
    (fourContactRectangle r s t).contains u :=
  chart_maximum_localized_of_witness r s t u hu (outsideWitness_of_check hc) hm

theorem fourContact_maximum_localized_of_certified
    (hc : ∀ r s t, fourContactCheck r s t = true)
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      ‖pinnedValue (manuscriptCoefficients 22) a b c‖ ≤
        ‖pinnedValue (manuscriptCoefficients 22) x y z‖) :
    ∃ (r s t : Fin 4) (u : Fin 3 → ℝ),
      (fourContactRectangle r s t).contains u ∧
        x = chart r (u 0) ∧ y = chart s (u 1) ∧ z = chart t (u 2) := by
  obtain ⟨r, a, ha, rfl⟩ := exists_chart x hx
  obtain ⟨s, b, hb, rfl⟩ := exists_chart y hy
  obtain ⟨t, c, hc', rfl⟩ := exists_chart z hz
  let u : Fin 3 → ℝ := ![a, b, c]
  have hu (i : Fin 3) : u i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> assumption
  have htest (i : Fin 3) : ‖samplePoint i‖ = 1 := chart_norm _ _
  exact ⟨r, s, t, u, chart_maximum_localized_of_certified _ _ _ _ hu (hc r s t)
    (hm _ _ _ (htest 0) (htest 1) (htest 2)), rfl, rfl, rfl⟩

end Tridisk.FreeCoordinate
