import Tridisk.UniformQuotient.ScalarMatrixBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Squared-norm estimates for an orthogonal sum of triangular two-coordinate blocks. -/

namespace Tridisk.Ray

open scoped BigOperators

/-- The three permutations independently name the two output rows and the second
input coordinate of each block. A zero bridge permits an isolated contraction. -/
theorem paired_energy {ι : Type*} [Fintype ι] (up matching down : Equiv.Perm ι)
    (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i, 0 ≤ c i)
    (hgap : ∀ i, c i ≠ 0 → b i ^ 2 < 1 ∧ c i ^ 2 ≤ (1 - a i ^ 2) * (1 - b i ^ 2))
    (x y : ι ⊕ ι → ℂ)
    (h₁ : ∀ i, y (Sum.inl (up i)) = (a i : ℂ) * x (Sum.inl i))
    (h₂ : ∀ i, y (Sum.inr (matching i)) =
      (c i : ℂ) * x (Sum.inl i) + (b i : ℂ) * x (Sum.inr (down i))) :
    (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2 := by
  have h (i : ι) : ‖y (Sum.inl (up i))‖ ^ 2 + ‖y (Sum.inr (matching i))‖ ^ 2 ≤
      ‖x (Sum.inl i)‖ ^ 2 + ‖x (Sum.inr (down i))‖ ^ 2 := by
    rw [h₁, h₂]
    by_cases hci : c i = 0
    · rw [hci, Complex.ofReal_zero, zero_mul, zero_add]
      have hna : ‖(a i : ℂ) * x (Sum.inl i)‖ ≤ ‖x (Sum.inl i)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i).1]
        nlinarith [mul_le_mul_of_nonneg_right (ha i).2 (norm_nonneg (x (Sum.inl i)))]
      have hnb : ‖(b i : ℂ) * x (Sum.inr (down i))‖ ≤ ‖x (Sum.inr (down i))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb i).1]
        nlinarith [mul_le_mul_of_nonneg_right (hb i).2 (norm_nonneg (x (Sum.inr (down i))))]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hna 2)
        (pow_le_pow_left₀ (norm_nonneg _) hnb 2)
    · exact triangular_complex_bound (ha i).1 (hb i).1 (hc i)
        (hgap i hci).1 (hgap i hci).2 _ _
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [Finset.sum_add_distrib] at hs
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have sum_perm (e : Equiv.Perm ι) (f : ι → ℝ) :
      (∑ i, f (e i)) = ∑ i, f i := Fintype.sum_equiv e _ _ (fun _ => rfl)
  convert hs using 1
  · rw [sum_perm up (fun q => ‖y (Sum.inl q)‖ ^ 2),
      sum_perm matching (fun q => ‖y (Sum.inr q)‖ ^ 2)]
  · rw [sum_perm down (fun q => ‖x (Sum.inr q)‖ ^ 2)]

end Tridisk.Ray

