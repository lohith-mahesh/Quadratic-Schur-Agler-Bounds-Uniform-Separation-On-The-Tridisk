import Tridisk.Foundations.ExtremeGramRank

/-!
# Two-row reduction in at most four variables

A rank-two complex column optimum can be written as a bilinear pairing of
two vectors with a joint coordinatewise squared norm bound.
-/

namespace Tridisk

open scoped ENNReal

variable {d : ℕ}

/-- Two complex rows suffice for an optimal quadratic pairing in dimension
at most four. A missing row is filled in by zero. -/
theorem exists_two_quadratic_rows (hd : d ≤ 4) (A : Fin d → Fin d → ℂ) :
    ∃ x y : Fin d → ℂ, (∀ i, ‖x i‖ ^ 2 + ‖y i‖ ^ 2 ≤ 1) ∧
      schurAglerNorm (quadraticPolynomial A) =
        ENNReal.ofReal ‖∑ i, ∑ j, A i j * (x i * x j + y i * y j)‖ := by
  obtain ⟨r, hr, w, hw, hnorm⟩ := exists_small_quadratic_maximizingPairing hd A
  have hc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hc with h0 | h1 | h2
  · subst r
    exact ⟨0, 0, by simp, by simpa [quadraticPairing] using hnorm⟩
  · subst r
    refine ⟨fun i => w i 0, 0, ?_, ?_⟩
    · simpa [Fin.sum_univ_one] using hw
    · simpa [quadraticPairing, Fin.sum_univ_one] using hnorm
  · subst r
    exact ⟨fun i => w i 0, fun i => w i 1, by simpa [Fin.sum_univ_two] using hw,
      by simpa [quadraticPairing, Fin.sum_univ_two] using hnorm⟩

/-- A symmetric coefficient matrix cancels the antisymmetric cross terms in
the change of variables from the two rows to the bilinear factors. -/
theorem twoRows_bilinear_pairing (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) (x y : Fin d → ℂ) :
    (∑ i, ∑ j, A i j * ((x i + Complex.I * y i) * (x j - Complex.I * y j))) =
      ∑ i, ∑ j, A i j * (x i * x j + y i * y j) := by
  have hzero : (∑ i, ∑ j, A i j * (y i * x j - x i * y j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have h (i j : Fin d) :
      A i j * ((x i + Complex.I * y i) * (x j - Complex.I * y j)) =
        A i j * (x i * x j + y i * y j) + Complex.I * (A i j * (y i * x j - x i * y j)) := by
    linear_combination (-A i j * y i * y j) * Complex.I_sq
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hzero, mul_zero, add_zero]

theorem exists_bilinear_quadratic_optimum (hd : d ≤ 4) (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) :
    ∃ u v : Fin d → ℂ, (∀ i, ‖u i‖ ^ 2 + ‖v i‖ ^ 2 ≤ 2) ∧
      schurAglerNorm (quadraticPolynomial A) =
        ENNReal.ofReal ‖∑ i, ∑ j, A i j * (u i * v j)‖ := by
  obtain ⟨x, y, h, hn⟩ := exists_two_quadratic_rows hd A
  refine ⟨fun i => x i + Complex.I * y i, fun i => x i - Complex.I * y i, fun i => ?_, ?_⟩
  · have hsq : ‖x i + Complex.I * y i‖ ^ 2 + ‖x i - Complex.I * y i‖ ^ 2 =
        2 * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hsq]
    linarith [h i]
  · simpa only [twoRows_bilinear_pairing A hA x y] using hn

end Tridisk
