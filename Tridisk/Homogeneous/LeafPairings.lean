import Tridisk.Homogeneous.LeafProfile
import Mathlib.Data.Complex.Norm

/-! Leaf profile in the complex torus and finite bilinear column models. -/

namespace Tridisk

open Real
open scoped BigOperators

noncomputable section

/-- Constant part of the leaf chord as a function of the real parent second moment. -/
def leafChordCenter (r : ℝ) : ℝ :=
  (leafProfileChord r 0 + leafProfileChord r 1) / 2

/-- Linear coefficient of the leaf chord as a function of the real parent second moment. -/
def leafChordSlope (r : ℝ) : ℝ :=
  (leafProfileChord r 1 - leafProfileChord r 0) / 2

theorem leaf_profile_chord_affine (r h : ℝ) :
    leafProfileChord r ((1 + h) / 2) = leafChordCenter r + leafChordSlope r * h := by
  unfold leafChordCenter leafChordSlope leafProfileChord
  split_ifs <;> ring

theorem leaf_chord_center_add_margin_le {r g : ℝ} (hr : 0 ≤ r) (hg : 7 * sqrt 21 / 27 ≤ g) :
    leafChordCenter r + (1 + r) * ((7 * sqrt 21 - 27) / 36) ≤ g * leafChordCenter r := by
  have h4 : (4 : ℝ) < sqrt 21 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hgn : 0 ≤ g - 1 := by linarith
  have hC : (3 / 4 : ℝ) * (1 + r) ≤ leafChordCenter r := by
    unfold leafChordCenter leafProfileChord
    split_ifs with hr4
    · nlinarith only [sq_nonneg (r - 2)]
    · linarith
  have hg' : (7 * sqrt 21 - 27) / 36 ≤ (g - 1) * (3 / 4) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hg' (show 0 ≤ 1 + r by positivity),
    mul_le_mul_of_nonneg_left hC hgn]

private theorem leaf_mul_self_re (w : ℂ) :
    (w * w).re = w.re ^ 2 - w.im ^ 2 := by
  simp [Complex.mul_re, pow_two]

/-- A scalar leaf phase attains at least the affine chord value. -/
theorem exists_leaf_scalar_phase_ge_chord {r : ℝ} (hr : 0 ≤ r) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      leafChordCenter r + leafChordSlope r * (u * u).re ≤
        (z * z + (r : ℂ) * (u * z)).re := by
  let U := |u.re|
  let V := |u.im|
  have huv : U ^ 2 + V ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun t : ℝ => t ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [U, V, sq_abs, pow_two] using h
  have hparent : (1 + (u * u).re) / 2 = U ^ 2 := by
    rw [leaf_mul_self_re]
    have hU : U ^ 2 = u.re ^ 2 := sq_abs _
    have hV : V ^ 2 = u.im ^ 2 := sq_abs _
    linarith only [huv, hU, hV]
  obtain ⟨x, y, hx, hy, hxy, hchord⟩ := exists_leaf_profile_ge_chord hr
    (show 0 ≤ U by positivity) (show 0 ≤ V by positivity) huv
  let xr := if 0 ≤ u.re then x else -x
  let yi := if 0 ≤ u.im then -y else y
  let z : ℂ := ⟨xr, yi⟩
  have hxr : xr ^ 2 = x ^ 2 := by dsimp [xr]; split_ifs <;> ring
  have hyi : yi ^ 2 = y ^ 2 := by dsimp [yi]; split_ifs <;> ring
  have hnorm : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change xr * xr + yi * yi = (1 : ℝ) ^ 2
    nlinarith only [hxr, hyi, hxy]
  have hxre : u.re * xr = U * x := by
    unfold xr U
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hyim : u.im * yi = -(V * y) := by
    unfold yi V
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  refine ⟨z, hnorm, ?_⟩
  rw [← leaf_profile_chord_affine, hparent]
  have hvalue : (z * z + (r : ℂ) * (u * z)).re = x ^ 2 - y ^ 2 + r * (U * x + V * y) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change xr * xr - yi * yi + r * (u.re * xr - u.im * yi) = _
    rw [hxre, hyim, ← pow_two, ← pow_two, hxr, hyi]
    ring
  rwa [hvalue]

/-- A finite leaf column can exceed the scalar chord only by the exact scalar margin. -/
theorem leaf_column_re_le_chord_add {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r)
    {u z : ι → ℂ} (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hz : ∑ i, ‖z i‖ ^ 2 = 1) :
    (∑ i, (z i * z i + (r : ℂ) * (u i * z i))).re ≤
      leafChordCenter r + leafChordSlope r * (∑ i, u i * u i).re +
        (1 + r) * ((7 * sqrt 21 - 27) / 36) := by
  let U := sqrt (∑ i, (u i).re ^ 2)
  let V := sqrt (∑ i, (u i).im ^ 2)
  let X := sqrt (∑ i, (z i).re ^ 2)
  let Y := sqrt (∑ i, (z i).im ^ 2)
  have hU : U ^ 2 = ∑ i, (u i).re ^ 2 := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hV : V ^ 2 = ∑ i, (u i).im ^ 2 := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hX : X ^ 2 = ∑ i, (z i).re ^ 2 := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : Y ^ 2 = ∑ i, (z i).im ^ 2 := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have huv : U ^ 2 + V ^ 2 = 1 := by
    rw [hU, hV, ← Finset.sum_add_distrib]
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← pow_two] using hu
  have hxy : X ^ 2 + Y ^ 2 = 1 := by
    rw [hX, hY, ← Finset.sum_add_distrib]
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← pow_two] using hz
  have hparent : (1 + (∑ i, u i * u i).re) / 2 = U ^ 2 := by
    simp only [Complex.re_sum, leaf_mul_self_re, Finset.sum_sub_distrib, ← hU, ← hV]
    linarith only [huv]
  have hre : (∑ i, (u i).re * (z i).re) ≤ U * X :=
    sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => (u i).re) (fun i => (z i).re)
  have him : -(∑ i, (u i).im * (z i).im) ≤ V * Y := by
    have h := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -(u i).im) (fun i => (z i).im)
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_sq, V, Y] using h
  have hpair : (∑ i, (z i * z i + (r : ℂ) * (u i * z i))).re =
      X ^ 2 - Y ^ 2 + r * ((∑ i, (u i).re * (z i).re) - ∑ i, (u i).im * (z i).im) := by
    have hcross (v w : ℂ) : ((r : ℂ) * (v * w)).re =
        r * (v.re * w.re - v.im * w.im) := by simp [Complex.mul_re]
    simp only [Complex.re_sum, Complex.add_re, leaf_mul_self_re, hcross]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hX, ← hY]
  rw [hpair, ← leaf_profile_chord_affine, hparent]
  have hcost := mul_le_mul_of_nonneg_left (show
      (∑ i, (u i).re * (z i).re) - ∑ i, (u i).im * (z i).im ≤ U * X + V * Y by
        linarith only [hre, him]) hr
  exact (add_le_add_left hcost _).trans (leaf_profile_le_chord_add hr
    (by dsimp [U]; positivity) (by dsimp [V]; positivity)
    (by dsimp [X]; positivity) (by dsimp [Y]; positivity) huv hxy)

end

end Tridisk

