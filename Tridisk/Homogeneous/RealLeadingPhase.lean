import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A vanishing imaginary pairing permits a common rotation to real
leading coordinates. -/

namespace Tridisk

open ComplexConjugate

private theorem phase_making_first_real {x y : ℂ} (hx : x ≠ 0)
    (h : (x * conj y).im = 0) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (r * x).im = 0 ∧ (r * y).im = 0 := by
  let a := ‖x‖
  let r := conj x / (a : ℂ)
  have ha : 0 < a := norm_pos_iff.mpr hx
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact div_self ha.ne'
  · have he : r * x = (a : ℂ) := by
      dsimp only [r]
      rw [div_mul_eq_mul_div, mul_comm (conj x), Complex.mul_conj, ← Complex.sq_norm]
      change ((a ^ 2 : ℝ) : ℂ) / (a : ℂ) = _
      rw [Complex.ofReal_pow, pow_two]
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')
    rw [he, Complex.ofReal_im]
  · have he : (conj x * y).im = 0 := by
      have hh := congrArg Complex.im (show conj (x * conj y) = conj x * y by simp)
      rw [Complex.conj_im, h, neg_zero] at hh
      exact hh.symm
    rw [show r * y = (conj x * y) / (a : ℂ) by
      dsimp only [r]; rw [div_mul_eq_mul_div], div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, he]
    ring

/-- If the imaginary part of the Hermitian pairing vanishes, both complex
entries become real under one unimodular multiplier, including zero cases. -/
theorem exists_phase_real_pair (x y : ℂ) (h : (x * conj y).im = 0) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (r * x).im = 0 ∧ (r * y).im = 0 := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · exact ⟨1, by simp [hy]⟩
    · obtain ⟨r, hr, hy', hx'⟩ := phase_making_first_real hy (show (y * conj (0 : ℂ)).im = 0 by simp)
      exact ⟨r, hr, hx', hy'⟩
  · exact phase_making_first_real hx h

end Tridisk
