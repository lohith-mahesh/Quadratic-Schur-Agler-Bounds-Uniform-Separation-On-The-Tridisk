import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Exact identities for the real part of the contact tests in the
equilateral local-rigidity gauge. The sign of the exceptional coordinate's
imaginary part is arbitrary. -/

namespace Tridisk.ContactGeometry

noncomputable def equilateralContactValue (r : ℝ) (w : ℂ) : ℂ :=
  ((1 + r)/6 : ℝ) * (2 + w^2) - 2 * (1 + 2*w)

noncomputable def exceptionalPoint (r b : ℝ) : ℂ := ⟨(r-7)/4, b⟩

theorem contact_value_components {r b : ℝ} (hr : r^2 = 13) (hb : b^2 = (7*r-23)/8) :
    equilateralContactValue r (exceptionalPoint r b) = ⟨(r+16)/6, -(r+7)*b/2⟩ := by
  apply Complex.ext
  · simp [equilateralContactValue, exceptionalPoint, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-(r+1)/6) * hb + (r/96-9/32) * hr
  · simp [equilateralContactValue, exceptionalPoint, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (b/12) * hr

theorem equilateral_circle_identities {r b : ℝ} (hr : r^2 = 13) (hb : b^2 = (7*r-23)/8) :
    let w := exceptionalPoint r b
    let Q := equilateralContactValue r w
    (star Q * (w+2)^2).re = 0 ∧
      (star Q * (w^2-1)).re = (25*r-86)/6 ∧
      (star Q * (2*(1-w))).re = (29+17*r)/6 := by
  dsimp only
  rw [contact_value_components hr hb]
  simp [exceptionalPoint, pow_two, Complex.mul_re, Complex.mul_im]
  constructor
  · linear_combination (-r^2/4 - 13*r/6 - 53/12) * hb + (-5*r/24 - 95/96) * hr
  constructor
  · linear_combination (-r^2/4 - r/6 + 115/12) * hb + (19/32 - 5*r/24) * hr
  · linear_combination (r + 7) * hb + (19/24) * hr

end Tridisk.ContactGeometry
