import Tridisk.Foundations.Constants

/-! Exact disk parameters and the cost of discarding a coordinate map. -/

namespace Tridisk

open Complex
open scoped ComplexConjugate BigOperators

noncomputable def derivativeThreshold : ℝ := 9 / 20
noncomputable def discardedSlopeCap : ℝ := 79 / 80

noncomputable def derivativeCenter (v : ℂ) : ℂ := v / (Real.sqrt 3 : ℂ)
noncomputable def derivativeSlope (u v : ℂ) : ℂ :=
  ((2 / 3 : ℂ) * u) / (1 - (‖derivativeCenter v‖ : ℂ) ^ 2)

private theorem normSq_derivativeCenter (v : ℂ) :
    ‖derivativeCenter v‖ ^ 2 = ‖v‖ ^ 2 / 3 := by
  rw [derivativeCenter, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num)]

theorem derivativeCenter_norm_lt_one {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2) :
    ‖derivativeCenter v‖ < 1 := by
  by_contra! hh
  nlinarith only [h, sq_nonneg ‖u‖, normSq_derivativeCenter v,
    mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖derivativeCenter v‖ + 1 by positivity)]

theorem derivativeSlope_norm {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2) :
    ‖derivativeSlope u v‖ = 2 * ‖u‖ / (3 - ‖v‖ ^ 2) := by
  rw [derivativeSlope, norm_div, norm_mul, norm_div]
  have he : (1 - (‖derivativeCenter v‖ : ℂ) ^ 2) = ((1 - ‖derivativeCenter v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (by linarith only [normSq_derivativeCenter v, h, sq_nonneg ‖u‖]), normSq_derivativeCenter]
  norm_num
  field_simp [show (3 : ℝ) - ‖v‖ ^ 2 ≠ 0 by linarith only [h, sq_nonneg ‖u‖]]

theorem derivativeSlope_norm_le_one {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2) :
    ‖derivativeSlope u v‖ ≤ 1 := by
  rw [derivativeSlope_norm h, div_le_one (by linarith only [h, sq_nonneg ‖u‖])]
  nlinarith only [h, sq_nonneg (‖u‖ - 1)]

theorem derivativeSlope_cancel {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2) :
    (1 - (‖derivativeCenter v‖ : ℂ) ^ 2) * derivativeSlope u v = (2/3 : ℂ) * u := by
  have hR : (1 : ℝ) - ‖derivativeCenter v‖ ^ 2 ≠ 0 := by
    linarith only [normSq_derivativeCenter v, h, sq_nonneg ‖u‖]
  have hC : (1 : ℂ) - (‖derivativeCenter v‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hR
  rw [derivativeSlope, mul_div_cancel₀ _ hC]

theorem discarded_derivativeSlope_lt {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2)
    (hc : ‖conj (derivativeCenter v) * derivativeSlope u v‖ < derivativeThreshold) :
    ‖derivativeSlope u v‖ < discardedSlopeCap := by
  let X := ‖v‖ ^ 2
  let R : ℝ := 3888 / 6241
  let d := discardedSlopeCap
  change ‖derivativeSlope u v‖ < d
  by_contra! hb
  have hD : 0 < d := by norm_num [d, discardedSlopeCap]
  have hX : X ≤ R := by
    rw [norm_mul, norm_conj] at hc
    have H : ‖derivativeCenter v‖ * d < derivativeThreshold :=
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt hc
    have H2 := mul_pos (sub_pos.mpr H) (show 0 < derivativeThreshold + ‖derivativeCenter v‖ * d by
      have hτ : 0 < derivativeThreshold := by norm_num [derivativeThreshold]
      positivity)
    have HP := normSq_derivativeCenter v
    change _ = X / 3 at HP
    norm_num [d, discardedSlopeCap, derivativeThreshold] at H2
    dsimp [R]
    nlinarith only [H2, HP]
  have hmono : 0 ≤ d ^ 2 * (3 - X) ^ 2 - 4 * (2-X) -
      (d ^ 2 * (3 - R) ^ 2 - 4 * (2-R)) := by
    have hh : 0 ≤ d ^ 2 * (6 - X - R) - 4 := by
      norm_num [d, discardedSlopeCap, R] at hX ⊢
      linarith only [hX]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX) hh]
  have hval : 0 < d ^ 2 * (3 - R) ^ 2 - 4 * (2 - R) := by
    norm_num [d, discardedSlopeCap, R]
  have hpos : 0 < 3 - X := by dsimp [X]; linarith only [h, sq_nonneg ‖u‖]
  have hb' : d * (3 - X) ≤ 2 * ‖u‖ := by
    rw [derivativeSlope_norm h] at hb
    exact (le_div_iff₀ hpos).1 hb
  have hs := mul_nonneg (sub_nonneg.mpr hb')
    (show 0 ≤ 2 * ‖u‖ + d * (3-X) by positivity)
  change ‖u‖ ^ 2 + X ≤ 2 at h
  nlinarith only [hs, hval, hmono, h]

private theorem sum_norm_le_finset {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le _ _

/-- Bounding all unweighted derivatives by one controls the loss from
deleting the derivatives of the maps whose slopes are uniformly smaller. -/
theorem retainedDerivative_deficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (b w : ι → ℂ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hw : ∑ i, ‖w i‖ ≤ 1)
    (hd : ∀ i, i ∉ K → ‖b i‖ ≤ discardedSlopeCap) :
    1 - ‖∑ i ∈ K, w i * b i‖ ≤ 80 * (1 - ‖∑ i, w i * b i‖) := by
  let T := Finset.univ \ K
  let U := ∑ i, w i * b i
  let V := ∑ i ∈ K, w i * b i
  let W := ∑ i ∈ T, w i * b i
  have hUV : W + V = U := by
    exact Finset.sum_sdiff (Finset.subset_univ _) 
  have hU : ‖U‖ ≤ ∑ i, ‖w i‖ * ‖b i‖ := by
    simpa only [U, norm_mul] using sum_norm_le_finset Finset.univ (fun i => w i * b i)
  have hcost : (∑ i ∈ T, ‖w i‖ * (1 - ‖b i‖)) ≤ 1 - ‖U‖ := by
    have h1 : (∑ i ∈ T, ‖w i‖ * (1 - ‖b i‖)) ≤ ∑ i, ‖w i‖ * (1 - ‖b i‖) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun i _ _ => mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hb i))
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h1 ⊢
    linarith only [h1, hw, hU]
  have hW : ‖W‖ ≤ 79 * (∑ i ∈ T, ‖w i‖ * (1 - ‖b i‖)) := by
    have H : ‖W‖ ≤ ∑ i ∈ T, ‖w i‖ * ‖b i‖ := by
      simpa only [W, norm_mul] using sum_norm_le_finset T (fun i => w i * b i)
    apply H.trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hb := hd i (Finset.mem_sdiff.mp hi).2
    norm_num [discardedSlopeCap] at hb
    have hb' : ‖b i‖ ≤ 79 * (1 - ‖b i‖) := by linarith only [hb]
    simpa only [mul_left_comm (79 : ℝ)] using mul_le_mul_of_nonneg_left hb' (norm_nonneg (w i))
  have hh : ‖U‖ ≤ ‖W‖ + ‖V‖ := by rw [← hUV]; exact norm_add_le _ _
  change 1 - ‖V‖ ≤ 80 * (1 - ‖U‖)
  linarith only [hh, hW, hcost]

end Tridisk
