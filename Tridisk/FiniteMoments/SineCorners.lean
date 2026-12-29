import Tridisk.FiniteMoments.PartialGradeLifts

/-! # Exact sine-weighted corners for a finite tower -/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace

variable {d N : ℕ} {H : Fin N → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

namespace PartialGradeShifts

noncomputable def sineCopy (S : PartialGradeShifts d H) (offset : ℕ) (x : S.Space) :
    S.Space :=
  fun i => (gradeSine N ((i.val : ℤ) + offset) : ℂ) • x i

theorem sineCopy_norm_le (S : PartialGradeShifts d H) {offset : ℕ} (ho : offset ≤ 1)
    (x : S.Space) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖S.sineCopy offset x‖ ≤ Real.sqrt (sineMass N) := by
  have hM : 0 ≤ sineMass N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
  rw [← pow_two, ← pow_two, Real.sq_sqrt hM, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i : Fin N, gradeSine N ((i.val : ℤ) + offset) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sineCopy, norm_smul, Complex.norm_real]
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
      apply mul_le_of_le_one_right (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx i) _).trans_eq (one_pow _)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range fun i : ℕ => gradeSine N ((i : ℤ) + offset) ^ 2]
      interval_cases offset
      · simp [sineMass]
      · simpa using sineMass_shift N

private theorem sineWeight_eq_zero_of_misses {i k : ℕ} (hi : i < N)
    (hk : k ≤ 2) (hm : N ≤ i + k ∨ N ≤ i + 1) :
    gradeSine N ((i : ℤ) + 1) * gradeSine N ((i : ℤ) + k) = 0 := by
  by_cases h : N ≤ i + 1
  · have he : i + 1 = N := by omega
    have he' : (i : ℤ) + 1 = (N : ℤ) := by exact_mod_cast he
    simp [he']
  · have he : i + k = N := by omega
    have he' : (i : ℤ) + k = (N : ℤ) := by exact_mod_cast he
    simp [he']

/-- The two shifted copies produce the three exact weights c, 1, c. -/
theorem sineWordCorner (S : PartialGradeShifts d H) (w : List (Fin d))
    (hw : w.length ≤ 2) (x y : S.Space) (v : ℂ)
    (hv : ∀ i : Fin N, i.val + 1 < N → i.val + w.length < N →
      ⟪y i, (w.map S.lift).prod x i⟫_ℂ = v) :
    ⟪S.sineCopy 1 y, (w.map S.lift).prod (S.sineCopy 0 x)⟫_ℂ =
      ((if w.length = 1 then 1 else Real.cos (Real.pi / N)) * sineMass N : ℝ) * v := by
  rw [PiLp.inner_apply]
  trans ∑ i : Fin N,
      (gradeSine N ((i.val : ℤ) + 1) * gradeSine N ((i.val : ℤ) + w.length) : ℝ) * v
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + w.length < N
    · rw [show S.sineCopy 0 x =
        (fun j => (gradeSine N j.val : ℂ) • x j : S.Space) by funext j; simp [sineCopy]]
      rw [S.word_apply_weights w x _ i h]
      simp only [sineCopy, Nat.cast_one, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Nat.cast_add, Complex.ofReal_mul]
      by_cases hi : i.val + 1 < N
      · rw [hv i hi h]
        ring
      · have hz : (i.val : ℤ) + 1 = (N : ℤ) := by exact_mod_cast (show i.val + 1 = N by omega)
        simp [hz]
    · rw [S.word_apply_zero w _ i (by omega), inner_zero_right,
        sineWeight_eq_zero_of_misses i.isLt hw (Or.inl (by omega)), Complex.ofReal_zero, zero_mul]
  · rw [← Finset.sum_mul, ← Complex.ofReal_sum, sineOverlap hw]

theorem sineCorner_norm_le (S : PartialGradeShifts d H) (A : Operator S.Space)
    (x y : S.Space) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖⟪S.sineCopy 1 y, A (S.sineCopy 0 x)⟫_ℂ‖ ≤ sineMass N * ‖A‖ := by
  have hm : 0 ≤ sineMass N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ‖S.sineCopy 1 y‖ * ‖A (S.sineCopy 0 x)‖ := norm_inner_le_norm .. 
    _ ≤ Real.sqrt (sineMass N) * (‖A‖ * Real.sqrt (sineMass N)) := by
      apply mul_le_mul (S.sineCopy_norm_le (by decide) y hy)
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (S.sineCopy_norm_le (by decide) x hx) (norm_nonneg _)))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      calc
        _ = Real.sqrt (sineMass N) ^ 2 * ‖A‖ := by ring
        _ = _ := by rw [Real.sq_sqrt hm]

end PartialGradeShifts
end Tridisk.FiniteMoments
