import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Polarization turns the scalar quadratic envelope into the norm
inequality for its symmetric two-by-two matrix. -/

namespace Tridisk

open ComplexConjugate

theorem pair_norm_sq_le_of_symmetric_quadratic {a b c : ℂ}
    (h : ∀ u v : ℂ, ‖a * u ^ 2 + 2 * b * u * v + c * v ^ 2‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2)
    (u v : ℂ) :
    ‖a * u + b * v‖ ^ 2 + ‖b * u + c * v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  let q (u v : ℂ) := a * u ^ 2 + 2 * b * u * v + c * v ^ 2
  have hpolar (x y : ℂ) :
      4 * ((a * u + b * v) * x + (b * u + c * v) * y) =
        q (u + x) (v + y) - q (u - x) (v - y) := by
    dsimp [q]
    ring
  let x := conj (a * u + b * v)
  let y := conj (b * u + c * v)
  have hr :
      (a * u + b * v) * x + (b * u + c * v) * y =
        ((‖a * u + b * v‖ ^ 2 + ‖b * u + c * v‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [x, y]
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add]
  have hn := (norm_sub_le (q (u + x) (v + y)) (q (u - x) (v - y))).trans
    (add_le_add (h (u + x) (v + y)) (h (u - x) (v - y)))
  rw [← hpolar, norm_mul, hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hn
  have h₁ := parallelogram_law_with_norm ℂ u x
  have h₂ := parallelogram_law_with_norm ℂ v y
  have hx : ‖x‖ = ‖a * u + b * v‖ := Complex.norm_conj _
  have hy : ‖y‖ = ‖b * u + c * v‖ := Complex.norm_conj _
  norm_num at hn
  rw [hx] at h₁
  rw [hy] at h₂
  linarith

end Tridisk
