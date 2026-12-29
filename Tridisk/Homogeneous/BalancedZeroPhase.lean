import Tridisk.Certificates.BalancedPlane
import Tridisk.Homogeneous.EquilateralScalar

/-! At zero phase separation the leading plane is independent of the
choice of orthonormal basis. Its distinguished coefficient recovers the
normalized equilateral polynomial. -/

namespace Tridisk.Certificates.BalancedPlane

/-- The diagonal-to-plane multiplier of the normalized equilateral quadratic. -/
noncomputable def lambdaStar : ℝ := (alpha - 2) / (alpha + 1)

theorem lambdaStar_formula : lambdaStar = (Real.sqrt 13 - 11) / (Real.sqrt 13 + 7) := by
  unfold lambdaStar alpha
  have h : Real.sqrt 13 + 7 ≠ 0 := by linarith [Real.sqrt_nonneg 13]
  field_simp [h]
  <;> ring

theorem F_zero_phase (r : ℝ) (z : Fin 3 → ℂ) :
    F r 0 z = (1 / 3 : ℂ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - V z := by
  let u := cayley r
  let X := (Real.sqrt (1/6) : ℂ) * (2*z 0-(z 1+z 2))
  let Y := (Real.sqrt (1/2) : ℂ) * (z 1-z 2)
  have h0 : cayley 0 = 1 := by apply Complex.ext <;> norm_num [cayley]
  have hu := norm_cayley r
  have hu' : u.re^2 + u.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [show ‖u‖ = 1 from hu, one_pow, Complex.normSq_apply] at h
    nlinarith
  have huc : (u.re : ℂ)^2 + (u.im : ℂ)^2 = 1 := by exact_mod_cast hu'
  have hx : X^2 = (1/6 : ℂ) * (2*z 0-(z 1+z 2))^2 := by
    dsimp [X]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast <;> rfl
  have hy : Y^2 = (1/2 : ℂ) * (z 1-z 2)^2 := by
    dsimp [Y]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast <;> rfl
  change (1/3 : ℂ) * (((u.re : ℂ)*X + (u.im:ℂ)*Y)^2 +
    (cayley 0)^2 * (-((u.im:ℂ)*X) + (u.re:ℂ)*Y)^2) = _
  rw [h0, one_pow, one_mul]
  calc
    _ = (1/3 : ℂ) * (((u.re : ℂ)^2 + (u.im : ℂ)^2)*(X^2+Y^2)) := by ring
    _ = _ := by rw [huc, one_mul, hx,hy]; unfold V; ring

theorem F_zero_phase_equilateral (r : ℝ) (z : Fin 3 → ℂ) :
    F r 0 z + (lambdaStar : ℂ) * V z =
      (1 / (3 * (alpha + 1) : ℝ) : ℝ) *
        symmetricQuadratic (alpha : ℂ) (-1) (z 0) (z 1) (z 2) := by
  rw [F_zero_phase]
  unfold V lambdaStar symmetricQuadratic
  have ha : (alpha : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show alpha + 1 ≠ 0 by linarith [alpha_bounds.1])
  push_cast
  field_simp [ha]
  <;> ring

end Tridisk.Certificates.BalancedPlane
