import Tridisk.Foundations.Constants
import Tridisk.Homogeneous.SymmetricProbe

/-! The exact scalar torus norm of the equilateral witness. -/

namespace Tridisk

/-- Maximization of the scalar probe's concave quadratic. -/
theorem symmetricQuadratic_normSq_le_profile {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Complex.normSq (symmetricQuadratic (a : ℂ) (-1) x y z) ≤
      symmetricProfile a * (a + 1) ^ 2 := by
  obtain ⟨r, hnr, hprod⟩ := exists_normalizing_rotation hx hy hz
  have hxr : ‖r * x‖ = 1 := by simp [norm_mul, hnr, hx]
  have hyr : ‖r * y‖ = 1 := by simp [norm_mul, hnr, hy]
  have hzr : ‖r * z‖ = 1 := by simp [norm_mul, hnr, hz]
  have h := symmetricValue_normSq_le ha.le hxr hyr hzr hprod
  dsimp at h
  rw [← symmetricQuadratic_of_product_one a hxr hyr hzr hprod,
    symmetricQuadratic_rotation, Complex.normSq_mul, ← Complex.sq_norm (r ^ 2), norm_pow,
    hnr, one_pow, one_pow, one_mul] at h
  refine h.trans ?_
  let u := Complex.normSq (r * x + r * y + r * z)
  change -(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u +
    27 * a * (a + 1) / 2 ≤ symmetricProfile a * (a + 1) ^ 2
  have hA : 0 < a * (1 - a) := mul_pos ha (sub_pos.mpr hb)
  have h1 : a + 1 ≠ 0 := ne_of_gt (by positivity)
  have h2 : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
  have h : symmetricProfile a * (a + 1) ^ 2 -
      (-(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u +
        27 * a * (a + 1) / 2) =
        a * (1 - a) / 2 * (u - (a + 1) * (4 - 5 * a) / (a * (1 - a))) ^ 2 := by
    unfold symmetricProfile
    field_simp [ha.ne', h1, h2]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem equilateral_normSq_le {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Complex.normSq (symmetricQuadratic (alpha : ℂ) (-1) x y z) ≤
      (3 * (alpha + 1) / gamma) ^ 2 := by
  refine (symmetricQuadratic_normSq_le_profile (by linarith [alpha_bounds.1] : 0 < alpha)
    (by linarith [alpha_bounds.2]) hx hy hz).trans ?_
  rw [symmetricProfile_alpha, div_pow (3 * (alpha + 1))]
  apply le_of_eq
  ring

/-- The phase of the singleton coordinate in an equilateral norming point. -/
noncomputable def equilateralPhase : ℂ :=
  let u := (Real.sqrt 13 - 7) / 4
  ⟨u, Real.sqrt (1 - u ^ 2)⟩

theorem equilateralPhase_norm : ‖equilateralPhase‖ = 1 := by
  let u := (Real.sqrt 13 - 7) / 4
  have hu : -1 < u ∧ u < 1 := by
    dsimp [u]
    constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]
  have h : 0 ≤ 1 - u ^ 2 := by
    nlinarith only [mul_nonneg (by linarith only [hu.1] : 0 ≤ 1 + u)
      (by linarith only [hu.2] : 0 ≤ 1 - u)]
  have hs : ‖equilateralPhase‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change u * u + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1
    nlinarith only [Real.sq_sqrt h]
  nlinarith only [hs, norm_nonneg equilateralPhase]

private theorem symmetric_singleton_normSq (a : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.normSq (symmetricQuadratic (a : ℂ) (-1) 1 1 w) =
      8*a^2*w.re^2 + a^2 - 8*a*w.re^2 - 24*a*w.re - 4*a + 16*w.re + 20 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  simp only [symmetricQuadratic, Complex.normSq_apply, pow_succ, pow_zero, mul_one,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination -(a^2*w.re^2 + a^2*w.im^2 - 3*a^2 - 8*a*w.re + 4*a + 16) * h

theorem equilateral_normSq_attains :
    Complex.normSq (symmetricQuadratic (alpha : ℂ) (-1) 1 1 equilateralPhase) =
      (3 * (alpha + 1) / gamma) ^ 2 := by
  rw [symmetric_singleton_normSq alpha equilateralPhase_norm]
  have hp : equilateralPhase.re = (Real.sqrt 13 - 7) / 4 := rfl
  rw [hp, div_pow (3 * (alpha + 1)), gamma_sq]
  unfold alpha
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hn : (35 + 13 * Real.sqrt 13) / 54 ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  linear_combination ((13 * Real.sqrt 13 ^ 3 - 199 * Real.sqrt 13 ^ 2 -
    71 * Real.sqrt 13 + 4641) / 3888) * hs

/-- The equilateral scalar bound is attained on the entire complex torus test
class, not merely among real or permutation-symmetric inputs. -/
theorem equilateralTorus_value :
    IsGreatest
      {v : ℝ | ∃ x y z : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
        v = ‖symmetricQuadratic (alpha : ℂ) (-1) x y z‖}
      (3 * (alpha + 1) / gamma) := by
  have ha : 0 < alpha := by linarith [alpha_bounds.1]
  have hpos : 0 < 3 * (alpha + 1) / gamma :=
    div_pos (mul_pos (by norm_num) (by linarith only [ha])) gamma_pos
  constructor
  · refine ⟨1, 1, equilateralPhase, norm_one, norm_one, equilateralPhase_norm, ?_⟩
    have h := equilateral_normSq_attains
    rw [← Complex.sq_norm] at h
    exact ((sq_eq_sq₀ (norm_nonneg _) hpos.le).mp h).symm
  · rintro v ⟨x, y, z, hx, hy, hz, rfl⟩
    have h := equilateral_normSq_le hx hy hz
    rw [← Complex.sq_norm] at h
    exact (sq_le_sq₀ (norm_nonneg _) hpos.le).mp h

end Tridisk
