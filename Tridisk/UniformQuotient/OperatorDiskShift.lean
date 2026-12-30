import Tridisk.Foundations.Norms
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A strict operator disk shift

The Hilbert-space defect of the scalar Möbius transformation yields a uniform
strict bound, not merely a pointwise inequality on vectors.
-/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Tridisk.UniformQuotient

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem disk_shift_defect (a : ℝ) (x y : H) :
    ‖x + (a : ℂ) • y‖ ^ 2 - ‖(a : ℂ) • x + y‖ ^ 2 =
      (1 - a ^ 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  rw [@norm_add_sq ℂ _ _ _ _ x ((a : ℂ) • y), @norm_add_sq ℂ _ _ _ _ ((a : ℂ) • x) y,
    inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_pow, sq_abs]
  ring

/-- If the denominator has a specified right inverse then the resulting disk shift
is a strict contraction for every real parameter of absolute value below one. -/
theorem diskShift_strict (A B : Operator H) (hA : ‖A‖ < 1) {a : ℝ} (ha : |a| < 1)
    (hB : (1 + (a : ℂ) • A) * B = 1) :
    ‖((a : ℂ) • (1 : Operator H) + A) * B‖ < 1 := by
  let δ : ℝ := (1 - a ^ 2) * (1 - ‖A‖ ^ 2) / 4
  have haSq : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have hASq : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr haSq) (sub_pos.mpr hASq)) (by norm_num)
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    nlinarith [sq_nonneg a, sq_nonneg ‖A‖, mul_nonneg (sub_nonneg.mpr haSq.le) (sq_nonneg ‖A‖)]
  let r := Real.sqrt (1 - δ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrlt : r < 1 := by
    dsimp [r]
    calc
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  refine (ContinuousLinearMap.opNorm_le_bound _ hr (fun z ↦ ?_)).trans_lt hrlt
  let x := B z
  have hx : x + (a : ℂ) • A x = z := by
    have h := DFunLike.congr_fun hB z
    simpa [x, ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply] using h
  change ‖(a : ℂ) • x + A x‖ ≤ r * ‖z‖
  have hAx : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
  have hz : ‖z‖ ≤ 2 * ‖x‖ := by
    rw [← hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hb₁ : ‖A x‖ ≤ ‖x‖ := hAx.trans (mul_le_of_le_one_left (norm_nonneg _) hA.le)
    linarith [mul_le_of_le_one_left (norm_nonneg (A x)) ha.le]
  have hzSq : ‖z‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    have hh := mul_self_le_mul_self (norm_nonneg _) hz
    nlinarith
  have hAxSq : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
    have hh := mul_self_le_mul_self (norm_nonneg _) hAx
    nlinarith
  have hdef := disk_shift_defect a x (A x)
  rw [hx] at hdef
  have hdiff : (1 - ‖A‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by linarith
  have hdiff' := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr haSq.le)
  have hcomp := mul_le_mul_of_nonneg_left hzSq hδ.le
  have hh : (1 - a ^ 2) * ((1 - ‖A‖ ^ 2) * ‖x‖ ^ 2) = δ * (4 * ‖x‖ ^ 2) := by
    dsimp [δ]
    ring
  rw [hh] at hdiff'
  have hrSq : r ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hfinal : ‖(a : ℂ) • x + A x‖ ^ 2 ≤ (r * ‖z‖) ^ 2 := by
    rw [mul_pow, hrSq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hfinal

section Neumann

variable [CompleteSpace H] [Nontrivial H]

omit [CompleteSpace H] [Nontrivial H] in
private theorem norm_negative_shift_lt_one (A : Operator H) (hA : ‖A‖ < 1)
    {a : ℝ} (ha : |a| < 1) : ‖-((a : ℂ) • A)‖ < 1 := by
  rw [norm_neg]
  refine (norm_smul_le (a : ℂ) A).trans_lt ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg A) ha.le).trans_lt hA

/-- The Neumann series for the operator denominator of a real disk shift. -/
def diskShiftInverse (A : Operator H) (a : ℝ) : Operator H :=
  ∑' n : ℕ, (-((a : ℂ) • A)) ^ n

theorem diskShiftInverse_right (A : Operator H) (hA : ‖A‖ < 1) {a : ℝ} (ha : |a| < 1) :
    (1 + (a : ℂ) • A) * diskShiftInverse A a = 1 := by
  simpa only [sub_neg_eq_add, diskShiftInverse] using
    mul_neg_geom_series (-((a : ℂ) • A)) (norm_negative_shift_lt_one A hA ha)

theorem diskShiftInverse_left (A : Operator H) (hA : ‖A‖ < 1) {a : ℝ} (ha : |a| < 1) :
    diskShiftInverse A a * (1 + (a : ℂ) • A) = 1 := by
  simpa only [sub_neg_eq_add, diskShiftInverse] using
    geom_series_mul_neg (-((a : ℂ) • A)) (norm_negative_shift_lt_one A hA ha)

theorem commute_diskShiftInverse (A S : Operator H) (hA : ‖A‖ < 1) {a : ℝ}
    (ha : |a| < 1) (hAS : Commute S A) : Commute S (diskShiftInverse A a) := by
  have hs : Summable (fun n : ℕ ↦ (-((a : ℂ) • A)) ^ n) :=
    summable_geometric_of_norm_lt_one (norm_negative_shift_lt_one A hA ha)
  show S * diskShiftInverse A a = diskShiftInverse A a * S
  rw [diskShiftInverse, ← hs.tsum_mul_left, ← hs.tsum_mul_right]
  exact tsum_congr (fun n ↦ ((hAS.smul_right (a : ℂ)).neg_right.pow_right n).eq)

/-- The operator Möbius shift together with its canonical inverse denominator. -/
def operatorDiskShift (A : Operator H) (a : ℝ) : Operator H :=
  ((a : ℂ) • (1 : Operator H) + A) * diskShiftInverse A a

theorem operatorDiskShift_strict (A : Operator H) (hA : ‖A‖ < 1) {a : ℝ} (ha : |a| < 1) :
    ‖operatorDiskShift A a‖ < 1 :=
  diskShift_strict A (diskShiftInverse A a) hA ha (diskShiftInverse_right A hA ha)

theorem commute_operatorDiskShift (A S : Operator H) (hA : ‖A‖ < 1) {a : ℝ}
    (ha : |a| < 1) (hAS : Commute S A) : Commute S (operatorDiskShift A a) :=
  (((Commute.one_right S).smul_right (a : ℂ)).add_right hAS).mul_right
    (commute_diskShiftInverse A S hA ha hAS)

end Neumann

end
end Tridisk.UniformQuotient

