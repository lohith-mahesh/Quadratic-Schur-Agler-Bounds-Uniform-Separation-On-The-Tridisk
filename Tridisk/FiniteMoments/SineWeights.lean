import Tridisk.FiniteMoments.FejerCorners
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Sine weights for finite graded shifts

The adjacent overlap follows from the Dirichlet sine recurrence. Normalizing
by the actual squared mass avoids a separate finite trigonometric sum.
-/

namespace Tridisk.FiniteMoments

open Finset

noncomputable def gradeSine (N : ℕ) (j : ℤ) : ℝ :=
  Real.sin ((j : ℝ) * (Real.pi / N))

noncomputable def sineMass (N : ℕ) : ℝ :=
  ∑ j ∈ range N, gradeSine N j ^ 2

@[simp] theorem gradeSine_zero (N : ℕ) : gradeSine N 0 = 0 := by
  simp [gradeSine]

@[simp] theorem gradeSine_end (N : ℕ) : gradeSine N (N : ℤ) = 0 := by
  by_cases h : N = 0
  · simp [h]
  · have hR : (N : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [gradeSine, Int.cast_natCast]
    rw [show (N : ℝ) * (Real.pi / N) = Real.pi by field_simp, Real.sin_pi]

private theorem sineStep (N : ℕ) (j : ℤ) :
    gradeSine N (j + 1) + gradeSine N (j - 1) =
      2 * Real.cos (Real.pi / N) * gradeSine N j := by
  simp only [gradeSine, Int.cast_add, Int.cast_sub, Int.cast_one]
  rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
  ring

theorem sineMass_pos {N : ℕ} (hN : 3 ≤ N) : 0 < sineMass N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hangle : Real.pi / (N : ℝ) < Real.pi := by
    apply (div_lt_iff₀ (by linarith)).2
    nlinarith [Real.pi_pos]
  have hsin : 0 < gradeSine N 1 := by
    simpa [gradeSine] using Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos (by linarith : (0 : ℝ) < N)) hangle
  unfold sineMass
  exact (sq_pos_of_pos hsin).trans_le
    (single_le_sum (fun (j : ℕ) _ => sq_nonneg (gradeSine N (j : ℤ)))
      (mem_range.mpr (by omega : 1 < N)))

theorem cosineGrade_pos {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / N) := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < N), Real.pi_pos]
  · apply (div_lt_iff₀ (by linarith)).2
    nlinarith [Real.pi_pos]

theorem sineMass_shift (N : ℕ) :
    (∑ j ∈ range N, gradeSine N ((j : ℤ) + 1) ^ 2) = sineMass N := by
  rw [show (∑ j ∈ range N, gradeSine N ((j : ℤ) + 1) ^ 2) =
      ∑ j ∈ range N, (fun j : ℕ => gradeSine N (j : ℤ) ^ 2) (j + 1) by push_cast; rfl]
  have h := Finset.sum_range_succ' (fun j : ℕ => gradeSine N (j : ℤ) ^ 2) N
  rw [Finset.sum_range_succ] at h
  simpa [sineMass] using h.symm

private theorem sineAdjacent_reverse (N : ℕ) :
    (∑ j ∈ range N, gradeSine N j * gradeSine N ((j : ℤ) - 1)) =
      ∑ j ∈ range N, gradeSine N j * gradeSine N ((j : ℤ) + 1) := by
  let f (j : ℕ) := gradeSine N j * gradeSine N ((j : ℤ) - 1)
  have h := Finset.sum_range_succ' f N
  rw [Finset.sum_range_succ] at h
  have hz : f 0 = 0 := by simp [f]
  have hn : f N = 0 := by simp [f]
  rw [hz, hn, add_zero, add_zero] at h
  rw [show (∑ j ∈ range N, gradeSine N j * gradeSine N ((j : ℤ) - 1)) =
    ∑ j ∈ range N, f j by rfl, h]
  apply sum_congr rfl
  intro j _
  simp [f, mul_comm]

theorem sineAdjacent (N : ℕ) :
    (∑ j ∈ range N, gradeSine N j * gradeSine N ((j : ℤ) + 1)) =
      Real.cos (Real.pi / N) * sineMass N := by
  have h (j : ℕ) := congrArg (fun t => gradeSine N j * t) (sineStep N (j : ℤ))
  simp only [mul_add] at h
  have ht (j : ℕ) :
      gradeSine N j * gradeSine N ((j : ℤ) + 1) +
        gradeSine N j * gradeSine N ((j : ℤ) - 1) =
      (2 * Real.cos (Real.pi / N)) * gradeSine N j ^ 2 := by rw [h]; ring
  have hs := sum_congr (rfl : range N = range N) (fun j _ => ht j)
  rw [sum_add_distrib, sineAdjacent_reverse, ← mul_sum] at hs
  change _ + _ = _ * sineMass N at hs
  linarith

theorem sineAdjacent_shift (N : ℕ) :
    (∑ j ∈ range N, gradeSine N ((j : ℤ) + 1) * gradeSine N ((j : ℤ) + 2)) =
      Real.cos (Real.pi / N) * sineMass N := by
  let f (j : ℕ) := gradeSine N j * gradeSine N ((j : ℤ) + 1)
  have h := Finset.sum_range_succ' f N
  rw [Finset.sum_range_succ] at h
  have hz : f 0 = 0 := by simp [f]
  have hn : f N = 0 := by simp [f]
  rw [hz, hn, add_zero, add_zero] at h
  rw [show (∑ j ∈ range N, gradeSine N ((j : ℤ) + 1) * gradeSine N ((j : ℤ) + 2)) =
    ∑ j ∈ range N, f (j + 1) by
      apply sum_congr rfl
      intro j _
      simp [f, add_assoc, show (1 : ℤ) + 1 = 2 by decide], ← h]
  exact sineAdjacent N

theorem sineOverlap {N k : ℕ} (hk : k ≤ 2) :
    (∑ i : Fin N, gradeSine N ((i.val : ℤ) + 1) *
        gradeSine N ((i.val : ℤ) + k)) =
      (if k = 1 then 1 else Real.cos (Real.pi / N)) * sineMass N := by
  rw [Fin.sum_univ_eq_sum_range fun i : ℕ =>
    gradeSine N ((i : ℤ) + 1) * gradeSine N ((i : ℤ) + k)]
  interval_cases k
  · simpa [mul_comm] using sineAdjacent N
  · simpa [pow_two] using sineMass_shift N
  · simpa using sineAdjacent_shift N

end Tridisk.FiniteMoments
