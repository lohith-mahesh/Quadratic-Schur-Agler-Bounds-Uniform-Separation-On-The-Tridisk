import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A strictly negative Hessian along a segment converts a small
gradient residual at its initial point into a bound on the distance
from that point to a stationary contact. -/

namespace Tridisk.FreeCoordinate

open Set

theorem stationary_distance_of_segment_gap (g : ℝ → ℝ) {δ ε d : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hc : ContinuousOn g (Icc 0 1))
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt g v t ∧ v ≤ -δ*d^2)
    (hinit : g 0 ≤ ε*d) (hstationary : g 1 = 0) : d ≤ ε/δ := by
  by_cases hz : d = 0
  · exact hz ▸ div_nonneg hε hδ.le
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  have hdiff : DifferentiableOn ℝ g (Ioo 0 1) := by
    intro t ht
    obtain ⟨v,hv,_⟩ := hder t ht
    exact hv.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,hpar⟩ := exists_deriv_eq_slope g zero_lt_one hc hdiff
  obtain ⟨v,hv,hlim⟩ := hder t ht
  rw [hv.deriv,hstationary,zero_sub,sub_zero,div_one] at hpar
  apply (le_div_iff₀ hδ).2
  suffices h : (d*δ)*d ≤ ε*d by exact le_of_mul_le_mul_right h hp
  nlinarith only [hinit,hlim,hpar]

end Tridisk.FreeCoordinate
