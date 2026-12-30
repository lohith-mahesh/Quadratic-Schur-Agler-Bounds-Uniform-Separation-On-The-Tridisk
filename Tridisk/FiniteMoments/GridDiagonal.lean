import Tridisk.FiniteMoments.GridSlack
import Tridisk.FiniteMoments.GridWrap

/-! # The geometric diagonal metric and its strict defect -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped BigOperators ComplexOrder

variable {m : ℕ} [NeZero m]

def total (b : Box m) : ℕ := ∑ i, (b i).val

omit [NeZero m] in
theorem total_le (b : Box m) : total b ≤ 3 * (m - 1) := by
  calc
    total b ≤ ∑ _ : Fin 3, (m - 1) := Finset.sum_le_sum (fun i _ => by have := (b i).isLt; omega)
    _ = _ := by simp

theorem total_previous (i : Fin 3) (b : Box m) (h : b i ≠ 0) :
    total (previous i b) + 1 = total b := by
  cases m with
  | zero => exact (b i).elim0
  | succ n =>
    classical
    have hval : (previous i b i).val + 1 = (b i).val := by
      have hb : (b i).val ≠ 0 := fun hz => h (Fin.ext hz)
      simp [previous, Fin.coe_sub_one, h]
      omega
    rw [total, total, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_assoc, hval]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [previous, Function.update_of_ne (Finset.mem_erase.mp hj).1]

noncomputable def diagonalWeight (a : ℝ) (b : Box m) : ℝ := a ^ total b

noncomputable def diagonalMetric (a : ℝ) : Matrix (Box m) (Box m) ℂ := by
  classical
  exact Matrix.diagonal fun b => diagonalWeight a b

omit [NeZero m] in
theorem diagonalMetric_psd (a : ℝ) (ha : 0 ≤ a) :
    (diagonalMetric (m := m) a).PosSemidef := by
  classical
  exact Matrix.PosSemidef.diagonal (fun b => Complex.zero_le_real.mpr (pow_nonneg ha _))

omit [NeZero m] in
theorem diagonalMetric_entry_le (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∀ b c : Box m, ‖diagonalMetric a b c‖ ≤ 1 := by
  classical
  intro b c
  by_cases h : b = c
  · subst c
    simpa [diagonalMetric, diagonalWeight, abs_of_nonneg ha] using
      (pow_le_one₀ ha ha₁ : a ^ total b ≤ 1)
  · simp [diagonalMetric, Matrix.diagonal_apply_ne _ h]

omit [NeZero m] in
theorem diagonalMetric_energy (a : ℝ) (x : Box m → ℂ) :
    energy (diagonalMetric a) x = ∑ b, diagonalWeight a b * ‖x b‖^2 := by
  classical
  simp only [energy, form, diagonalMetric, mulVec_diagonal, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Pi.star_apply, Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem diagonalMetric_defect (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (i : Fin 3) (x : Box m → ℂ) :
    energy (diagonalMetric (1 - 1/(m : ℝ))) (wrap 0 i x) + sumNormSq x / (64*(m : ℝ))
      ≤ energy (diagonalMetric (1 - 1/(m : ℝ))) x := by
  let a : ℝ := 1 - 1 / (m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact sub_nonneg.mpr ((div_le_iff₀ hmR).mpr (by simpa))
  rw [diagonalMetric_energy, diagonalMetric_energy]
  change (∑ b, diagonalWeight a b * ‖wrap 0 i x b‖^2) + _ ≤
    ∑ b, diagonalWeight a b * ‖x b‖^2
  have hwrap : (∑ b, diagonalWeight a b * ‖wrap 0 i x b‖^2)
      ≤ a * ∑ b, diagonalWeight a b * ‖x b‖^2 := by
    rw [Finset.mul_sum, ← Fintype.sum_equiv (previous i)
      (fun b => a * (diagonalWeight a (previous i b) * ‖x (previous i b)‖ ^ 2))
      (fun b => a * (diagonalWeight a b * ‖x b‖^2)) (by simp)]
    apply Finset.sum_le_sum
    intro b _
    by_cases h : b i = 0
    · simp only [wrap, LinearMap.coe_mk, AddHom.coe_mk, h, if_true, zero_mul,
        norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      unfold diagonalWeight
      positivity
    · simp only [wrap, LinearMap.coe_mk, AddHom.coe_mk, h, if_false, one_mul]
      rw [diagonalWeight, ← total_previous i b h, pow_succ, mul_left_comm a]
      simp [diagonalWeight, mul_assoc]
  have hmin : sumNormSq x / 64 ≤ ∑ b, diagonalWeight a b * ‖x b‖^2 := by
    rw [sumNormSq, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa [diagonalWeight, a, one_div] using boxDiagonal_ge m (total b) hm (total_le b)
  have hmin' := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hmR.le)
  have hidentity : sumNormSq x / (64*(m : ℝ)) = (m : ℝ)⁻¹ * (sumNormSq x / 64) := by
    field_simp [hmR.ne']; simp [mul_comm]
  rw [hidentity]
  have he : a + (m : ℝ)⁻¹ = 1 := by simp [a, one_div]
  refine (add_le_add hwrap hmin').trans_eq ?_
  rw [← add_mul, he, one_mul]

end Tridisk.FiniteMoments.Grid
