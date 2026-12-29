import Tridisk.Foundations.Constants
import Mathlib.Analysis.Complex.Basic

/-! The two analytic edges of the balanced-plane rectangle, and the
rigidity test at zero phase separation. -/

namespace Tridisk

/-- At small positive half-angle parameter, the opposite-sign probe
estimate is strictly larger than its value at zero. -/
theorem balanced_small_phase_bound {B C s : ℝ} (hB : 0 < B) (hs : 0 < s)
    (hs' : s ≤ 1/16) (hC : B/16 < C) :
    B < B * ((1 - s^2)/(1+s^2)) + C * ((2*s)/(1+s^2)) := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have hBs : B * s < C := (mul_le_mul_of_nonneg_left hs' hB.le).trans_lt (by linarith)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, lt_div_iff₀ hp]
  nlinarith only [mul_pos (sub_pos.mpr hBs) hs]

/-- On the large phase interval, the cube-root probe exceeds ρ. -/
theorem balanced_large_phase_bound {s : ℝ} (hs : 9/16 ≤ s) (hs' : s ≤ 1) :
    rho < 2 * s / (1 + s ^ 2) := by
  have h := balancedProbe_threshold
  refine h.trans_le ?_
  have hleft : 0 < 1 + (9/16 : ℝ) ^ 2 := by norm_num
  have hright : 0 < 1 + s ^ 2 := by positivity
  apply (div_le_div_iff₀ hleft hright).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 1 - (9/16 : ℝ) * s by nlinarith [hs'])]

/-- The two conjugate probes at zero phase separation satisfy the exact
Pythagorean lower estimate. -/
theorem balanced_conjugate_probes {lam lamstar : ℂ} {B : ℝ} :
    ‖lam - lamstar‖ ^ 2 + B ^ 2 ≤
      max (‖lam - lamstar + (B : ℂ) * Complex.I‖ ^ 2)
        (‖lam - lamstar - (B : ℂ) * Complex.I‖ ^ 2) := by
  let z := lam - lamstar
  have h : ‖z + (B : ℂ) * Complex.I‖^2 + ‖z - (B : ℂ) * Complex.I‖^2 =
      2 * (‖z‖^2 + B^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  change ‖z‖ ^ 2 + B ^ 2 ≤ max _ _
  have hp := le_max_left (‖z + (B : ℂ) * Complex.I‖ ^ 2) (‖z - (B : ℂ) * Complex.I‖ ^ 2)
  have hm := le_max_right (‖z + (B : ℂ) * Complex.I‖ ^ 2) (‖z - (B : ℂ) * Complex.I‖ ^ 2)
  linarith only [h, hp, hm]

/-- If both normalized probes at zero separation stay at the target, the
coefficient is the balanced one. -/
theorem balanced_rigidity {lam lamstar : ℂ} {B : ℝ}
    (hplus : ‖lam - lamstar + (B : ℂ) * Complex.I‖ ^ 2 ≤ B ^ 2)
    (hminus : ‖lam - lamstar - (B : ℂ) * Complex.I‖ ^ 2 ≤ B ^ 2) :
    lam = lamstar := by
  have h := balanced_conjugate_probes (lam := lam) (lamstar := lamstar) (B := B)
  have h' : ‖lam - lamstar‖ ^ 2 ≤ 0 := by linarith only [h.trans (max_le hplus hminus)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h', norm_nonneg (lam - lamstar)]))

end Tridisk
