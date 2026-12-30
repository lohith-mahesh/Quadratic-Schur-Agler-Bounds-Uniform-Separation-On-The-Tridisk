import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Recover linear moments from the diagonal and opposite off-diagonal
equilateral tests. The algebra is independent of the underlying Gram model. -/

namespace Tridisk.ContactGeometry

theorem oppositeMoment_bound {a b : ℂ} {r : ℝ}
    (h₁ : ‖a + b/2‖ ≤ r) (h₂ : ‖b+a/2‖ ≤ r) :
    ‖a‖ ≤ 2*r := by
  have h := norm_sub_le (((4/3 : ℝ) : ℂ) * (a+b/2)) (((2/3 : ℝ) : ℂ) * (b+a/2))
  have he : ((4/3 : ℝ) : ℂ) * (a+b/2) - ((2/3 : ℝ) : ℂ) * (b+a/2) = a := by
    push_cast
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)] at h
  linarith

theorem linearMoment_bound (a b : Fin 3 → ℂ) {r : ℝ}
    (hdiag : ∀ i, ‖a i-b i‖ ≤ 7*r)
    (hoff : ∀ i j, i ≠ j → ‖a j+b i/2‖ ≤ 16*r) :
    ∀ j, ‖b j‖ ≤ 46*r := by
  intro j
  let i := j+1
  have hij : i ≠ j := by fin_cases j <;> decide
  have hpair (i j : Fin 3) (hij : i ≠ j) : ‖b j+b i/2‖ ≤ 23*r := by
    have h := norm_sub_le (a j+b i/2) (a j-b j)
    rw [show (a j+b i/2)-(a j-b j) = b j+b i/2 by ring] at h
    linarith [hoff i j hij, hdiag j]
  calc
    ‖b j‖ ≤ 2*(23*r) := oppositeMoment_bound (hpair i j hij) (hpair j i hij.symm)
    _ = 46*r := by ring

end Tridisk.ContactGeometry
