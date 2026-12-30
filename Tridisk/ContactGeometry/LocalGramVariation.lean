import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Completing the square for the all-real positive Gram branch near the
equilateral extremizer. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_square_completion {a : ℝ} (ha : 0 < a) (s v : E) :
    -a * ‖s‖^2 - 2 * ⟪s, v⟫_ℝ ≤ (‖v‖^2)/a := by
  have hi : -⟪s, v⟫_ℝ ≤ ‖s‖ * ‖v‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  apply (le_div_iff₀ ha).2
  have hp := mul_le_mul_of_nonneg_left hi ha.le
  nlinarith [sq_nonneg (a*‖s‖-‖v‖)]

theorem variation_vector_bound (u : Fin 3 → E) (hu : ∀ j, ‖u j‖ ≤ 1) (b : Fin 3 → ℝ) :
    ‖∑ j, b j • u j‖^2 ≤ 3 * ∑ j, (b j)^2 := by
  have h : ‖∑ j, b j • u j‖ ≤ ∑ j, |b j| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (hu j) (abs_nonneg (b j))
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
  refine hh.trans ?_
  simp only [Fin.sum_univ_three, ← sq_abs (b 0), ← sq_abs (b 1), ← sq_abs (b 2)]
  nlinarith [sq_nonneg (|b 0| - |b 1|), sq_nonneg (|b 0| - |b 2|), sq_nonneg (|b 1| - |b 2|)]

theorem real_gram_variation (u : Fin 3 → E) (hu : ∀ j, ‖u j‖ ≤ 1) (b : Fin 3 → ℝ)
    {a : ℝ} (ha : 0 < a) (s : E) :
    -a * ‖s‖^2 - 2 * ⟪s, ∑ j, b j • u j⟫_ℝ ≤ (3 * ∑ j, (b j)^2)/a :=
  (inner_square_completion ha s _).trans
    (div_le_div_of_nonneg_right (variation_vector_bound u hu b) ha.le)

end Tridisk.ContactGeometry
