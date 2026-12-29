import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Resolve a complex column perturbation in the two real orthogonal
directions determined by a real-leading point. -/

namespace Tridisk

/-- Two real leading coordinates with real pairing yield the longitudinal
and transverse expansion used in the scalar probe. -/
theorem exists_realLeading_expansion (x y R L E : ℝ) (v w : ℂ)
    (hR : 0 < R) (hxy : x^2 + y^2 = R)
    (hpair : (x : ℂ)*v + (y : ℂ)*w = (L : ℂ))
    (henergy : ‖v‖^2 + ‖w‖^2 = E) :
    ∃ ξ : ℂ, ‖ξ‖^2 = E - L^2/R ∧ ∀ δ : ℂ,
      ((x : ℂ)+δ*v)^2+((y : ℂ)+δ*w)^2 =
        (R : ℂ) * (1 + ((L/R : ℝ) : ℂ)*δ)^2 + ξ^2*δ^2 := by
  let r := Real.sqrt R
  let U := (x : ℂ)*v + (y : ℂ)*w
  let V := -(y : ℂ)*v + (x : ℂ)*w
  have hr : 0 < r := Real.sqrt_pos.mpr hR
  have hrr : r^2 = R := Real.sq_sqrt hR.le
  let ξ := V / (r : ℂ)
  have he : ‖U‖^2 + ‖V‖^2 = R * E := by
    rw [← henergy, ← hxy]
    simp only [U, V, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
    ring
  have huw : U = (L : ℂ) := hpair
  have hV : ‖V‖^2 = R * E - L^2 := by
    rw [huw, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
    linarith
  refine ⟨ξ, ?_, ?_⟩
  · rw [show ‖ξ‖ = ‖V‖/r by simp [ξ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr],
      div_pow, hrr, hV, sub_div, mul_div_cancel_left₀ _ hR.ne']
  · intro δ
    have hiden : ((x : ℂ)+δ*v)^2 + ((y : ℂ)+δ*w)^2 =
        (R : ℂ) + 2 * U * δ + (v^2 + w^2)*δ^2 := by
      have h := congrArg Complex.ofReal hxy
      push_cast at h
      rw [← h]
      dsimp [U]
      ring
    have hsum : U^2 + V^2 = (R : ℂ)*(v^2+w^2) := by
      have h := congrArg Complex.ofReal hxy
      push_cast at h
      rw [← h]
      dsimp [U,V]
      ring
    have hξ : ξ^2 = V^2/(R : ℂ) := by
      dsimp only [ξ]
      rw [div_pow, ← Complex.ofReal_pow, hrr]
    have hsum' : v^2+w^2 = ((L : ℂ)^2 + V^2)/(R : ℂ) := by
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hR.ne')).mpr
      rw [← huw, hsum, mul_comm]
    rw [hiden, hsum', huw, hξ, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    ring

end Tridisk
