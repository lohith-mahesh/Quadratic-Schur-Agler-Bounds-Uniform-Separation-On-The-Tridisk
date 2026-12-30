import Tridisk.FreeCoordinate.FlatPatchRaw

/-! The rational flat defect is the difference of scalar squares after
clearing the Cayley denominators. -/

namespace Tridisk.FreeCoordinate
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open Complex

noncomputable def flatLower (u : ℝ) : ℂ := 1 - (u : ℂ)*I
noncomputable def flatUpper (u : ℝ) : ℂ := 1 + (u : ℂ)*I
noncomputable def flatCayley (u : ℝ) : ℂ := flatUpper u / flatLower u

theorem flatLower_ne_zero (u : ℝ) : flatLower u ≠ 0 := by
  intro e
  have h := congrArg Complex.re e
  simp [flatLower] at h

theorem flatLower_normSq (u : ℝ) : normSq (flatLower u) = 1 + u^2 := by
  simp [flatLower, normSq_apply, pow_two]

noncomputable def flatSignedValue (x y z : ℂ) : ℂ :=
  167 + 407*(x+y) + 111*(x^2+y^2) + (flatParameter : ℂ)*z^2 -
    225*x*y - 180*x*z + 180*y*z

noncomputable def flatCleared (x y t : ℝ) : ℂ :=
  let a := flatUpper x
  let b := flatUpper y
  let c := flatUpper t
  let d := flatLower x
  let e := flatLower y
  let f := flatLower t
  167*d^2*e^2*f^2 + 407*(a*d*e^2*f^2+d^2*b*e*f^2) +
    111*(a^2*e^2*f^2+d^2*b^2*f^2) + (flatParameter : ℂ)*d^2*e^2*c^2 -
      225*a*d*b*e*f^2 - 180*a*d*e^2*c*f + 180*d^2*b*e*c*f

theorem flatCleared_eq (x y t : ℝ) :
    flatCleared x y t =
      flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t) *
        (flatLower x ^ 2 * flatLower y ^ 2 * flatLower t ^ 2) := by
  have h₁ (u : ℝ) : flatCayley u * flatLower u ^ 2 = flatUpper u * flatLower u := by
    unfold flatCayley
    field_simp [flatLower_ne_zero]
    ring
  have h₂ (u : ℝ) : flatCayley u ^ 2 * flatLower u ^ 2 = flatUpper u ^ 2 := by
    unfold flatCayley
    field_simp [flatLower_ne_zero]
  symm
  calc
    _ = 167*(flatLower x)^2*(flatLower y)^2*(flatLower t)^2 +
        407*((flatCayley x*(flatLower x)^2)*(flatLower y)^2*(flatLower t)^2 +
          (flatLower x)^2*(flatCayley y*(flatLower y)^2)*(flatLower t)^2) +
        111*((flatCayley x^2*(flatLower x)^2)*(flatLower y)^2*(flatLower t)^2 +
          (flatLower x)^2*(flatCayley y^2*(flatLower y)^2)*(flatLower t)^2) +
        (flatParameter : ℂ)*(flatLower x)^2*(flatLower y)^2*(flatCayley t^2*(flatLower t)^2) -
        225*(flatCayley x*(flatLower x)^2)*(flatCayley y*(flatLower y)^2)*(flatLower t)^2 -
        180*(flatCayley x*(flatLower x)^2)*(flatLower y)^2*(flatCayley t*(flatLower t)^2) +
        180*(flatLower x)^2*(flatCayley y*(flatLower y)^2)*(flatCayley t*(flatLower t)^2) := by
          unfold flatSignedValue
          ring
    _ = _ := by simp only [h₁,h₂,flatCleared]; ring

theorem flatCleared_re (x y t : ℝ) : (flatCleared x y t).re = flatClearedRe x y t := by
  simp only [flatCleared, flatUpper, flatLower, flatClearedRe, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ratCast_re, Complex.ratCast_im]
  unfold flatParameter
  push_cast
  ring

theorem flatCleared_im (x y t : ℝ) : (flatCleared x y t).im = flatClearedIm x y t := by
  simp only [flatCleared, flatUpper, flatLower, flatClearedIm, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ratCast_re, Complex.ratCast_im]
  unfold flatParameter
  push_cast
  ring

theorem flatRawDefect_eq_normSq (x y t : ℝ) :
    flatRawDefect x y t =
      ((978 + (flatParameter : ℝ))^2 -
        normSq (flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t))) *
        ((1+x^2)^2 * (1+y^2)^2 * (1+t^2)^2) := by
  have h := congrArg normSq (flatCleared_eq x y t)
  rw [normSq_apply, ← pow_two, ← pow_two, flatCleared_re, flatCleared_im] at h
  simp only [normSq_mul, map_pow, flatLower_normSq] at h
  rw [flatRawDefect_eq, ← sub_add_eq_sub_sub, h]
  ring

end Tridisk.FreeCoordinate
