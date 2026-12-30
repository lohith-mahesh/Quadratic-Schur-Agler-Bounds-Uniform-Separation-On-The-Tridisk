import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Scalar comparisons in the pinned local-rigidity argument. The operator
and contact estimates enter as explicit hypotheses. -/

namespace Tridisk.ContactGeometry

/-- If a pinned corner is at least the target ratio, both scalar excess
and constant coefficient are quadratic in the perturbation, and its
equilateral deficit is quadratic as well. -/
theorem local_corner_restrictions {γ s e c d : ℝ}
    (hγ : (123/100 : ℝ) ≤ γ) (he : 0 ≤ e) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : c ≤ s) (h : γ * s ≤ -d + 100 * e * Real.sqrt d + c) :
    c ≤ 11000 * e^2 ∧ s ≤ 12000 * e^2 ∧ d ≤ 10000 * e^2 := by
  have hroot := Real.sqrt_nonneg d
  have hd' := Real.sq_sqrt hd
  have habsorb : (γ - 1) * s ≤ -d + 100 * e * Real.sqrt d := by linarith
  have hupper : -d + 100 * e * Real.sqrt d ≤ 2500 * e^2 := by
    nlinarith [sq_nonneg (Real.sqrt d - 50 * e)]
  have hs' : (23/100 : ℝ) * s ≤ 2500 * e^2 := by
    have hnonneg := mul_nonneg (show 0 ≤ γ - 123/100 by linarith) (hc.trans hs)
    linarith
  have hdiff : 0 ≤ -d + 100 * e * Real.sqrt d := by
    have hz := mul_nonneg (show 0 ≤ γ - 1 by linarith) (hc.trans hs)
    linarith
  have hh : Real.sqrt d ≤ 100 * e := by
    by_contra! hh
    have hneg := mul_pos (sub_pos.mpr hh) (lt_of_le_of_lt (mul_nonneg (by norm_num) he) hh)
    nlinarith
  have hd'' := (sq_le_sq₀ hroot (mul_nonneg (by norm_num) he)).2 hh
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg e]

/-- The squared second variation has enough slack for the contact correction. -/
theorem local_variation_gap {ε k v m a b : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^15) (hk : ε/2 < k)
    (hv : 0 ≤ v) (hm : 0 ≤ m) (ha : 3 ≤ a) (hb : 256/3 ≤ b)
    (hdecomp : k^2 ≤ 15 * m + 533 * v) :
    (3/125 : ℝ) * ε^2 < a*m + (b-20)*v - 1440000000 * ε^3 := by
  have hs : (ε/2)^2 < k^2 := (sq_lt_sq₀ (by positivity) (by linarith)).2 hk
  have ha' := mul_nonneg (sub_nonneg.mpr ha) hm
  have hb' := mul_nonneg (sub_nonneg.mpr hb) hv
  have ht := mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg ε)
  nlinarith

theorem local_strict_from_squared_gap {ε a b c upper : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^15) (hab : a + b < 12)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : (3/125 : ℝ) * ε^2 < a^2 - b^2)
    (hupper : upper ≤ b + c + 300000000000 * ε^3) :
    upper < a + c := by
  have hpos : a + b > 0 := by
    by_contra! h
    have : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    nlinarith [sq_nonneg ε]
  have hdiff : (1/500 : ℝ) * ε^2 < a - b := by
    by_contra! h
    have hprod := mul_le_mul_of_nonneg_right h hpos.le
    have hcap := mul_le_mul_of_nonneg_left hab.le (show (0 : ℝ) ≤ (1/500)*ε^2 by positivity)
    nlinarith
  have hsmall' := mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg ε)
  nlinarith

end Tridisk.ContactGeometry
