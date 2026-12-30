import Tridisk.FreeCoordinate.PeakAngularMatrix

/-! Fraction-free positivity of a fixed center matrix with a margin and a
quadratic-form estimate for all matrices in the enclosed error intervals. -/
namespace Tridisk.FreeCoordinate

open Certificates.PinnedDual
open scoped BigOperators

def peakMarginMatrix (k : Fin 4) : IntegerMatrix 3 :=
  fun i j => -peakCenter k i j - if i = j then 170 else 0

theorem peakMarginMatrix_symmetric (k : Fin 4) (i j : Fin 3) :
    peakMarginMatrix k i j = peakMarginMatrix k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

theorem peakMarginMatrix_checked (k : Fin 4) : pivotCheck 3 1 (peakMarginMatrix k) = true := by
  fin_cases k <;> decide +kernel

theorem peakError_symmetric (k : Fin 4) (i j : Fin 3) :
    peakError k i j = peakError k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

theorem peakError_nonneg (k : Fin 4) (i j : Fin 3) : 0 ≤ peakError k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

theorem peakError_row_le (k : Fin 4) (i : Fin 3) : ∑ j, peakError k i j ≤ 160 := by
  fin_cases k <;> fin_cases i <;> decide +kernel

private theorem qform_abs_error {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (E_symm : ∀ i j, E i j = E j i) (E_nonneg : ∀ i j, 0 ≤ E i j)
    (h : ∀ i j, |M i j| ≤ E i j) :
    qform M x ≤ ∑ i, (∑ j, E i j) * x i ^ 2 := by
  have hterm (i j : Fin n) :
      x i * M i j * x j ≤ E i j * ((x i ^ 2 + x j ^ 2) / 2) := by
    calc
      _ ≤ |x i * M i j * x j| := le_abs_self _
      _ = |M i j| * |x i * x j| := by simp only [abs_mul]; ring
      _ ≤ E i j * |x i * x j| := mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (E_nonneg i j)
        apply abs_le.mpr
        constructor <;> nlinarith only [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  unfold qform
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans_eq ?_
  have hswap : (∑ i, ∑ j, E i j * x j ^ 2) = ∑ i, ∑ j, E i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [E_symm]
  have hfactor (a b c : ℝ) : a * ((b + c) / 2) = (a * b + a * c) / 2 := by ring
  simp only [hfactor, ← Finset.sum_div, Finset.sum_add_distrib, hswap, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero, ← Finset.sum_mul]
  ring


theorem angularMatrix_peak_strict (k : Fin 4) (u x : Fin 3 → ℝ)
    (hu : ∀ i, (peakEndpoints k i).Encloses peakScale (u i)) :
    qform (angularMatrix (fun l => chart (peakRotation k l) (u l))) x ≤
      -(1 / 1000 : ℝ) * ∑ i, x i ^ 2 := by
  let A := angularMatrix (fun l => chart (peakRotation k l) (u l))
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => 10000 * A i j - peakCenter k i j
  let E : Matrix (Fin 3) (Fin 3) ℝ := fun i j => peakError k i j
  have hsym (i j : Fin 3) : E i j = E j i := by dsimp [E]; exact_mod_cast peakError_symmetric k i j
  have hnn (i j : Fin 3) : 0 ≤ E i j := by dsimp [E]; exact_mod_cast peakError_nonneg k i j
  have hb := qform_abs_error M E x hsym hnn (angularMatrix_peak_error k u hu)
  have hE : (∑ i, (∑ j, E i j) * x i ^ 2) ≤ 160 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := peakError_row_le k i
    dsimp [E]
    exact_mod_cast h
  have hc := pivotCheck_nonnegative (by decide : (0 : ℤ) < 1)
    (peakMarginMatrix_symmetric k) (peakMarginMatrix_checked k) x
  have hD : (∑ i : Fin 3, ∑ j : Fin 3, x i * (if i = j then (170 : ℝ) else 0) * x j) =
      170 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj
      simp [if_neg (Ne.symm hj)]
    · simp

  have hs : qform M x - qform (realEntries (peakMarginMatrix k)) x =
      10000 * qform A x + 170 * ∑ i, x i ^ 2 := by
    simp only [qform, M, realEntries, peakMarginMatrix, Int.cast_sub, Int.cast_neg, Int.cast_ite,
      Int.cast_zero, Int.cast_ofNat, ← Finset.sum_sub_distrib, Finset.mul_sum, ← hD, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change qform A x ≤ _
  linarith only [hs, hb.trans hE, hc]

end Tridisk.FreeCoordinate

