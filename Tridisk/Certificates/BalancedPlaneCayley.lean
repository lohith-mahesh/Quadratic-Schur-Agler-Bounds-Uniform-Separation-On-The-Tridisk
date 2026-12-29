import Tridisk.Certificates.BalancedPlane
import Mathlib.Data.Complex.Trigonometric

namespace Tridisk.Certificates.BalancedPlane

/-- The rational Cayley coordinates equal the trigonometric coordinates at
the tangent of the half-angle. -/
theorem cayley_tan_half (θ : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) :
    cayley (Real.tan (θ / 2)) = Complex.exp ((θ : ℂ) * Complex.I) := by
  let t := θ / 2
  have ht : θ = 2 * t := by dsimp [t]; ring
  have hc : Real.cos t ≠ 0 := hθ
  have hD : 1 + (Real.sin t / Real.cos t) ^ 2 = (Real.cos t ^ 2)⁻¹ := by
    field_simp [hc]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    change (1 - Real.tan t ^ 2) / (1 + Real.tan t ^ 2) = Real.cos θ
    rw [Real.tan_eq_sin_div_cos, hD, ht, Real.cos_two_mul']
    field_simp [hc]
  · rw [Complex.exp_ofReal_mul_I_im]
    change (2 * Real.tan t) / (1 + Real.tan t ^ 2) = Real.sin θ
    rw [Real.tan_eq_sin_div_cos, hD, ht, Real.sin_two_mul]
    field_simp [hc]
    ring

/-- At half-angle tangents the checked leading expression is exactly the
rotated two-plane quadratic with the second square weighted by (e^{2i\omega}). -/
theorem F_tan_half (θ ω : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) (hω : Real.cos (ω / 2) ≠ 0)
    (z : Fin 3 → ℂ) :
    F (Real.tan (θ / 2)) (Real.tan (ω / 2)) z =
      let u := (Real.sqrt (1 / 6) : ℂ) * (2 * z 0 - (z 1 + z 2))
      let v := (Real.sqrt (1 / 2) : ℂ) * (z 1 - z 2)
      (1 / 3 : ℂ) * (((Real.cos θ : ℂ) * u + (Real.sin θ : ℂ) * v) ^ 2 +
        Complex.exp ((2 * (ω : ℂ)) * Complex.I) *
          (-((Real.sin θ : ℂ) * u) + (Real.cos θ : ℂ) * v) ^ 2) := by
  rw [F, cayley_tan_half θ hθ, cayley_tan_half ω hω]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h : Complex.exp ((ω : ℂ) * Complex.I) ^ 2 =
      Complex.exp ((2 * (ω : ℂ)) * Complex.I) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [h]
  rfl

end Tridisk.Certificates.BalancedPlane
