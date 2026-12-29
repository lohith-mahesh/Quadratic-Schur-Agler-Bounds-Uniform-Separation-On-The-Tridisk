import Tridisk.MixedDegree.BlaschkeOrthogonality
import Tridisk.Foundations.Constants

/-!
# Retained Blaschke factors and the two deficit cutoffs

Each retained factor has a constant term with modulus at least the threshold.
The logarithmic derivative at the center decreases as the modulus grows.
-/

namespace Tridisk

open scoped ComplexConjugate BigOperators

variable {ι : Type*} {K : Finset ι} {c : ι → ℂ} {τ : ℝ}

theorem retainedBlaschke_norm_zero (K : Finset ι) (c : ι → ℂ) :
    ‖retainedBlaschke K c 0‖ = ∏ i ∈ K, ‖c i‖ ^ 2 := by
  simp only [retainedBlaschke, norm_prod, norm_pow, blaschkeFactor_zero, Complex.norm_conj]

theorem threshold_le_retainedBlaschke_norm_zero (hτ : 0 ≤ τ)
    (hc : ∀ i ∈ K, τ ≤ ‖c i‖) :
    τ ^ (2 * K.card) ≤ ‖retainedBlaschke K c 0‖ := by
  rw [retainedBlaschke_norm_zero, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i hi => pow_le_pow_left₀ hτ (hc i hi) 2)

private theorem hasDerivAt_blaschkeFactor_sq_zero (c : ℂ) :
    HasDerivAt (fun z => blaschkeFactor c z ^ 2)
      (2 * conj c * (1 - (‖c‖ : ℂ) ^ 2)) 0 := by
  simpa [blaschkeFactor, Complex.norm_conj] using
    (hasDerivAt_diskMobius_zero (conj c) 1).pow 2

private theorem factor_derivative_le {a : ℂ} (hτ : 0 < τ) (ha : τ ≤ ‖a‖) (ha' : ‖a‖ < 1) :
    ‖(2 : ℂ) * conj a * (1 - (‖a‖ : ℂ) ^ 2)‖ ≤
      ‖a‖ ^ 2 * (2 * (1 / τ - τ)) := by
  have hnorm : 0 < ‖a‖ := hτ.trans_le ha
  have hpos : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
  rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_conj, ← Complex.ofReal_one,
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos]
  have hdiff : 1 / ‖a‖ - ‖a‖ ≤ 1 / τ - τ :=
    sub_le_sub (one_div_le_one_div_of_le hτ ha) ha
  calc
    _ = ‖a‖ ^ 2 * (2 * (1 / ‖a‖ - ‖a‖)) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem retainedBlaschke_norm_deriv_zero_le [DecidableEq ι] (hτ : 0 < τ)
    (hc : ∀ i ∈ K, τ ≤ ‖c i‖ ∧ ‖c i‖ < 1) :
    ‖deriv (retainedBlaschke K c) 0‖ ≤
      ‖retainedBlaschke K c 0‖ * (2 * K.card * (1 / τ - τ)) := by
  have hd := HasDerivAt.finset_prod
    (u := K) (fun i _ => hasDerivAt_blaschkeFactor_sq_zero (c i))
  rw [show deriv (retainedBlaschke K c) 0 = _ from hd.deriv]
  rw [retainedBlaschke_norm_zero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ K, (∏ j ∈ K.erase i, ‖c j‖ ^ 2) *
        (‖c i‖ ^ 2 * (2 * (1 / τ - τ))) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [smul_eq_mul, norm_mul, norm_prod, norm_pow, blaschkeFactor_zero, Complex.norm_conj]
      have h := factor_derivative_le hτ (hc i hi).1 (hc i hi).2
      simp only [norm_mul, Complex.norm_conj] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      simp_rw [← mul_assoc, mul_comm (∏ j ∈ _, ‖c j‖ ^ 2) (‖c _‖ ^ 2)]
      calc
        _ = ∑ i ∈ K, (∏ j ∈ K, ‖c j‖ ^ 2) * (2 * (1 / τ - τ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_prod_erase K (fun j => ‖c j‖ ^ 2) hi]
          ring
        _ = _ := by simp [nsmul_eq_mul]; ring

theorem diskReductionBound_ge_one_of_blaschke_gap [DecidableEq ι] {s : ℝ}
    (hc : ∀ i ∈ K, (9 / 20 : ℝ) ≤ ‖c i‖ ∧ ‖c i‖ < 1) (hs : 0 ≤ s)
    (hgap : (1 + s) * ‖retainedBlaschke K c 0‖ ≤
      ‖deriv (retainedBlaschke K c) 0‖ * Real.sqrt s + 2 * s) :
    1 ≤ diskReductionBound K.card s := by
  let P0 := ‖retainedBlaschke K c 0‖
  let A := 2 * (K.card : ℝ) * (1 / (9 / 20) - 9 / 20)
  have hP : (9 / 20 : ℝ) ^ (2 * K.card) ≤ P0 :=
    threshold_le_retainedBlaschke_norm_zero (by norm_num) (fun i hi => (hc i hi).1)
  have hpos : 0 < P0 := (by positivity : 0 < (9 / 20 : ℝ) ^ (2 * K.card)).trans_le hP
  have hderiv : ‖deriv (retainedBlaschke K c) 0‖ ≤ P0 * A :=
    retainedBlaschke_norm_deriv_zero_le (by norm_num) hc
  have h₁ : (1 + s) * P0 ≤ (P0 * A) * Real.sqrt s + 2 * s :=
    hgap.trans (add_le_add_right (mul_le_mul_of_nonneg_right hderiv (Real.sqrt_nonneg _)) _)
  have h₂ : 1 + s ≤ A * Real.sqrt s + 2 * s / P0 := by
    rw [← le_div_iff₀ hpos] at h₁
    calc
      _ ≤ (P0 * A * Real.sqrt s + 2 * s) / P0 := h₁
      _ = _ := by field_simp; ring
  exact ((le_add_of_nonneg_right hs).trans h₂).trans
    (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hP) _)

theorem retainedBlaschke_deficit_test [DecidableEq ι] (K : Finset ι) (c : ι → ℂ)
    (hlo : ∀ i ∈ K, (9 / 20 : ℝ) ≤ ‖c i‖) (hhi : ∀ i ∈ K, ‖c i‖ < 1)
    {s F0 : ℝ} (hs : 0 ≤ s) (hFs : F0 ≤ Real.sqrt s)
    (hgap : (1 + s) * ‖retainedBlaschke K c 0‖ ≤
      ‖deriv (retainedBlaschke K c) 0‖ * F0 + 2 * s) :
    1 ≤ diskReductionBound K.card s :=
  diskReductionBound_ge_one_of_blaschke_gap (fun i hi => ⟨hlo i hi, hhi i hi⟩) hs
    (hgap.trans (add_le_add_right (mul_le_mul_of_nonneg_left hFs (norm_nonneg _)) _))

theorem diskReductionBound_mono (k : ℕ) : Monotone (diskReductionBound k) := by
  intro s t hst
  unfold diskReductionBound
  have hcoef : 0 ≤ (2 * (k : ℝ)) * (1 / (9 / 20) - 9 / 20) :=
    mul_nonneg (by positivity) (by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) hcoef)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) (by positivity))

theorem deficit_lt_of_four_retained {s : ℝ} (hs : 1 ≤ diskReductionBound 4 s) :
    1 / 38000 < s := by
  by_contra! h
  have hh := hs.trans ((diskReductionBound_mono 4) h)
  linarith only [hh, fourMap_cutoff]

theorem deficit_lt_of_atMostThree_retained {k : ℕ} (hk : k ≤ 3) {s : ℝ}
    (hs : 1 ≤ diskReductionBound k s) : 1 / 475 < s := by
  by_contra! h
  have hh := hs.trans ((diskReductionBound_mono k) h)
  linarith only [hh, atMostThreeMap_cutoff hk]

end Tridisk
