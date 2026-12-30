import Tridisk.FreeCoordinate.ContactSymmetry

/-! The simultaneous conjugation and swap-negate symmetry reduces the
scalar certificate to the sixteen charts whose third rotation is zero. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ComplexConjugate

theorem upper_ne_zero (t : ℝ) : upper t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [upper] at this

theorem chart_two (t : ℝ) : chart 2 t = -chart 0 t := by
  simp [chart, turn, GaussianInt.toComplex_def', neg_div]

theorem chart_reflect (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    chart 0 ((1 - t) / (1 + t)) = I * lower t / upper t := by
  let s : ℝ := (1 - t) / (1 + t)
  have hd : 0 < 1 + t := by linarith only [ht.1]
  have hs : s * (1 + t) = 1 - t := div_mul_cancel₀ _ hd.ne'
  have hline : s + t = 1 - s * t := by nlinarith only [hs]
  have hsym : upper s * upper t = I * (lower s * lower t) := by
    apply Complex.ext <;>
      simp [upper, lower, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hline]
  simp only [show (turn 0 : ℂ) = 1 by simp [turn, GaussianInt.toComplex_one],
    chart, one_mul]
  change upper s / lower s = I * lower t / upper t
  rw [div_eq_div_iff (lower_ne_zero s) (upper_ne_zero t), mul_assoc, mul_comm (lower t)]
  exact hsym

theorem reflect_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) / (1 + t) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < 1 + t := by linarith only [ht.1]
  exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hd.le, (div_le_one hd).2 (by linarith only [ht.1])⟩

theorem chart_conj_three (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conj (chart 3 t) = chart 0 ((1 - t) / (1 + t)) := by
  rw [chart_reflect t ht]
  simp [chart, turn, upper, lower, GaussianInt.toComplex_def', sub_eq_add_neg]

theorem chart_conj_one (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conj (chart 1 t) = -chart 0 ((1 - t) / (1 + t)) := by
  rw [chart_reflect t ht]
  simp [chart, turn, upper, lower, GaussianInt.toComplex_def', sub_eq_add_neg, neg_div]

theorem pinned_bound_from_third_zero
    (B : ℝ)
    (h : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖pinnedValue (manuscriptCoefficients 22) x y (chart 0 t)‖ ≤ B)
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖pinnedValue (manuscriptCoefficients 22) x y z‖ ≤ B := by
  obtain ⟨r, t, ht, hchart⟩ := exists_chart z hz
  rw [← hchart]
  fin_cases r
  · exact h x y hx hy t ht
  · have hcase := h (conj y) (conj x) (by simpa) (by simpa) _ (reflect_mem t ht)
    -- Apply swap-negation to the conjugate triple.
    have he : pinnedValue (manuscriptCoefficients 22) (conj y) (conj x)
          (chart 0 ((1 - t) / (1 + t))) =
        conj (pinnedValue (manuscriptCoefficients 22) x y (chart 1 t)) := by
      rw [← manuscriptPinned_conj]
      rw [← manuscriptPinned_swap_negate (22 : ℤ) (conj x) (conj y) (conj (chart 1 t))]
      rw [chart_conj_one t ht, neg_neg]
    rwa [he, Complex.norm_conj] at hcase
  · have hcase := h y x hy hx t ht
    have he : pinnedValue (manuscriptCoefficients 22) y x (chart 0 t) =
        pinnedValue (manuscriptCoefficients 22) x y (chart 2 t) := by
      rw [← manuscriptPinned_swap_negate (22 : ℤ) x y (chart 2 t), chart_two t, neg_neg]
    rwa [he] at hcase
  · have hcase := h (conj x) (conj y) (by simpa) (by simpa) _ (reflect_mem t ht)
    rw [← chart_conj_three t ht, manuscriptPinned_conj, Complex.norm_conj] at hcase
    exact hcase

end Tridisk.FreeCoordinate
