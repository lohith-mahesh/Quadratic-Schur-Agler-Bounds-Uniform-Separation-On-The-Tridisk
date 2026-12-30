import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic

/-! Exact extraction of the coefficient estimates used at a flat torus
contact. The inputs to these estimates are the single and pair sign probes
and the pure and mixed cubic coefficients from angular expansion. -/

namespace Tridisk.ContactGeometry

section FlatCoefficientEstimates

variable {ι : Type*} (b : ι → ℝ) (V : ι → ι → ℝ)

theorem flatContact_imaginary_eq_zero
    (hpure : ∀ i, (1 - b i) * V i i = 0)
    (hmixed : ∀ i j, i ≠ j → (1 - 2 * b i) * V i j - b j * V i i = 0)
    (hsingle : ∀ i, |V i i| ≤ |b i - 1| / 2)
    (hpair : ∀ i j, i ≠ j →
      |V i i + 2 * V i j + V j j| ≤ |b i + b j - 1| / 2)
    (hV : ∀ i j, V i j = V j i) : ∀ i j, V i j = 0 := by
  have hdiag (i : ι) : V i i = 0 := by
    rcases mul_eq_zero.mp (hpure i) with hi | hi
    · have h : b i - 1 = 0 := by linarith
      have h' := hsingle i
      rw [h, abs_zero, zero_div] at h'
      exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))
    · exact hi
  intro i j
  by_cases hij : i = j
  · subst j
    exact hdiag i
  have hi := hmixed i j hij
  have hj := hmixed j i (fun he => hij he.symm)
  rw [hdiag i, mul_zero, sub_zero] at hi
  rw [hdiag j, mul_zero, sub_zero, ← hV i j] at hj
  rcases mul_eq_zero.mp hi with hi | hi
  · rcases mul_eq_zero.mp hj with hj | hj
    · have h : b i + b j - 1 = 0 := by linarith
      have h' := hpair i j hij
      rw [hdiag i, hdiag j, h, abs_zero, zero_div, zero_add, add_zero,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h'
      exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    · exact hj
  · exact hi

theorem nearFlatContact_imaginary_diagonal
    (hpure : ∀ i, |(1 - b i) * V i i| ≤ 12 / 10^9)
    (hsingle : ∀ i, |V i i| ≤ |b i - 1| / 2 + 1 / 10^9)
    (i : ι) : |V i i| ≤ 80 / 10^6 := by
  by_cases hb : 3 / 20000 ≤ |1 - b i|
  · have h := hpure i
    rw [abs_mul] at h
    have hh := mul_le_mul_of_nonneg_right hb (abs_nonneg (V i i))
    linarith
  · have h := hsingle i
    have he : |b i - 1| = |1 - b i| := abs_sub_comm _ _
    rw [he] at h
    linarith [lt_of_not_ge hb]

theorem nearFlatContact_imaginary_offDiagonal
    (hweight : ∀ i, b i ∈ Set.Icc (0 : ℝ) 2)
    (hdiag : ∀ i, |V i i| ≤ 80 / 10^6)
    (hmixed : ∀ i j, i ≠ j → |(1 - 2 * b i) * V i j - b j * V i i| ≤ 78 / 10^9)
    (hpair : ∀ i j, i ≠ j →
      |V i i + 2 * V i j + V j j| ≤ |b i + b j - 1| / 2 + 1 / 10^9)
    (hV : ∀ i j, V i j = V j i) (i j : ι) (hij : i ≠ j) :
    |V i j| ≤ 64 / 10^4 := by
  have hlarge (a c : ι) (hac : a ≠ c) (hw : 201 / 8000 ≤ |1 - 2 * b a|) :
      |V a c| ≤ 64 / 10^4 := by
    have hT := abs_add_le ((1 - 2 * b a) * V a c - b c * V a a) (b c * V a a)
    rw [sub_add_cancel, abs_mul, abs_mul, abs_of_nonneg (hweight c).1] at hT
    have hprod : b c * |V a a| ≤ 2 * (80 / 10^6) :=
      mul_le_mul (hweight c).2 (hdiag a) (abs_nonneg _) (by norm_num)
    have hb := mul_le_mul_of_nonneg_right hw (abs_nonneg (V a c))
    linarith [hmixed a c hac]
  by_cases hi : 201 / 8000 ≤ |1 - 2 * b i|
  · exact hlarge i j hij hi
  by_cases hj : 201 / 8000 ≤ |1 - 2 * b j|
  · rw [hV i j]
    exact hlarge j i (fun he => hij he.symm) hj
  have hab (a : ℝ) (ha : |1 - 2 * a| < 201 / 8000) : |a - 1 / 2| ≤ 201 / 16000 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_lt.mp ha).2], by linarith [(abs_lt.mp ha).1]⟩
  have hi' := hab (b i) (lt_of_not_ge hi)
  have hj' := hab (b j) (lt_of_not_ge hj)
  have hsum : |b i + b j - 1| ≤ 201 / 8000 := by
    rw [show b i + b j - 1 = (b i - 1 / 2) + (b j - 1 / 2) by ring]
    linarith [abs_add_le (b i - 1 / 2) (b j - 1 / 2)]
  have h₁ := abs_add_le (V i i + 2 * V i j + V j j) (-(V i i + V j j))
  rw [← sub_eq_add_neg, abs_neg] at h₁
  rw [show V i i + 2 * V i j + V j j - (V i i + V j j) = 2 * V i j by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₁
  linarith [abs_add_le (V i i) (V j j), hdiag i, hdiag j, hpair i j hij]

end FlatCoefficientEstimates

end Tridisk.ContactGeometry

