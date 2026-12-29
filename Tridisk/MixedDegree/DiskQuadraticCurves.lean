import Tridisk.MixedDegree.BlaschkeOrthogonality
import Tridisk.MixedDegree.DerivativeLoss

/-! Derivatives of quadratic disk curves and the directional phase bound. -/

namespace Tridisk

open Complex Metric
open scoped ComplexConjugate BigOperators

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadraticGradient (A : ι → ι → ℂ) (a : ι → ℂ) (i : ι) : ℂ :=
  2 * ∑ j, A i j * a j

omit [Fintype ι] in
@[simp] theorem keptDiskMap_zero (K : Finset ι) (a b : ι → ℂ) (i : ι) :
    keptDiskMap K a b i 0 = a i := by simp [keptDiskMap]

omit [Fintype ι] in
theorem hasDerivAt_keptDiskMap_zero (K : Finset ι) (a b : ι → ℂ) (i : ι) :
    HasDerivAt (keptDiskMap K a b i) (if i ∈ K then (1 - (‖a i‖ : ℂ)^2) * b i else 0) 0 := by
  change HasDerivAt (fun z => keptDiskMap K a b i z) _ _
  by_cases h : i ∈ K
  · simpa [keptDiskMap, h] using hasDerivAt_diskMobius_zero (a i) (b i)
  · simpa [keptDiskMap, h] using hasDerivAt_const (0 : ℂ) (a i)

omit [DecidableEq ι] in
theorem hasDerivAt_diskQuadratic (A : ι → ι → ℂ) (hA : ∀ i j, A i j = A j i)
    (g : ι → ℂ → ℂ) (a d : ι → ℂ) (ha : ∀ i, g i 0 = a i)
    (hd : ∀ i, HasDerivAt (g i) (d i) 0) :
    HasDerivAt (fun z => diskQuadratic A (fun i => g i z))
      (∑ i, quadraticGradient A a i * d i) 0 := by
  have H := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    HasDerivAt.sum (u := Finset.univ) fun j _ => ( (hd i).mul (hd j) ).const_mul (A i j)
  simp only [ha] at H
  have e : (∑ i, ∑ j, A i j * (a i * d j)) = ∑ i, ∑ j, A i j * (d i * a j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i, mul_comm (a j) (d i)]
  convert H using 1
  simp only [mul_add, Finset.sum_add_distrib, e, quadraticGradient, mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  rw [← two_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def weightedGradient (A : ι → ι → ℂ) (a : ι → ℂ) (i : ι) : ℂ :=
  quadraticGradient A a i * (1 - (‖a i‖ : ℂ) ^ 2)

theorem deriv_keptDiskQuadratic_zero (K : Finset ι) (A : ι → ι → ℂ)
    (hA : ∀ i j, A i j = A j i) (a b : ι → ℂ) :
    deriv (fun z => diskQuadratic A (fun i => keptDiskMap K a b i z)) 0 =
      ∑ i ∈ K, weightedGradient A a i * b i := by
  have H := (hasDerivAt_diskQuadratic A hA (keptDiskMap K a b) a _
    (keptDiskMap_zero K a b) (hasDerivAt_keptDiskMap_zero K a b)).deriv
  rw [H]
  have hfilter : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
  conv_rhs => rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ K <;> simp [hi, weightedGradient, mul_assoc]

theorem keptDiskQuadratic_norm_le (K : Finset ι) (A : ι → ι → ℂ) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hQ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖diskQuadratic A z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ UnitDisk) :
    ‖diskQuadratic A (fun i => keptDiskMap K a b i z)‖ ≤ 1 :=
  hQ _ (fun i => keptDiskMap_norm_le_one K a b ha hb i hz)

theorem weightedGradient_norm_sum_le_one (A : ι → ι → ℂ) (hA : ∀ i j, A i j = A j i)
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (hQ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖diskQuadratic A z‖ ≤ 1) :
    ∑ i, ‖weightedGradient A a i‖ ≤ 1 := by
  let w (i : ι) := weightedGradient A a i
  let b (i : ι) := if w i = 0 then 1 else conj (w i) / (‖w i‖ : ℂ)
  have hb : ∀ i, ‖b i‖ = 1 := by
    intro i
    by_cases hi : w i = 0
    · simp [b, hi]
    · dsimp only [b]
      rw [if_neg hi, norm_div, norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hi)]
  have hw (i : ι) : w i * b i = (‖w i‖ : ℂ) := by
    by_cases hi : w i = 0
    · simp [b, hi]
    · dsimp only [b]
      rw [if_neg hi, ← mul_div_assoc, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow,
        pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))]
  let F : ℂ → ℂ := fun z => diskQuadratic A (fun i => keptDiskMap Finset.univ a b i z)
  have hf := (differentiableOn_diskQuadratic (A := A)
    (differentiableOn_keptDiskMap Finset.univ a b ha (fun i => (hb i).le)))
  have h := schwarzPick_at_zero (hf.mono ball_subset_closedBall) (fun z hz =>
    keptDiskQuadratic_norm_le Finset.univ A a b ha (fun i => (hb i).le) hQ
      ((mem_unitDisk_iff _).2 hz.le))
  have he : deriv F 0 = (↑(∑ i, ‖w i‖) : ℂ) := by
    rw [show deriv F 0 = deriv (fun z => diskQuadratic A
      (fun i => keptDiskMap Finset.univ a b i z)) 0 by rfl,
      deriv_keptDiskQuadratic_zero Finset.univ A hA a b]
    change ∑ i, w i * b i = _
    simp only [hw, Complex.ofReal_sum]
  change ‖deriv F 0‖ ≤ 1 - _ at h
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    norm_nonneg _)] at h
  linarith only [h, sq_nonneg ‖F 0‖]

theorem deriv_fullQuadratic_scaled (A : ι → ι → ℂ) (hA : ∀ i j, A i j = A j i)
    (u v : ι → ℂ) (huv : ∀ i, ‖u i‖^2 + ‖v i‖^2 ≤ 2) :
    deriv (fun z => diskQuadratic A (fun i =>
      keptDiskMap Finset.univ (fun j => derivativeCenter (v j))
        (fun j => derivativeSlope (u j) (v j)) i z)) 0 =
    ((4 / (3 * Real.sqrt 3) : ℝ) : ℂ) * ∑ i, ∑ j, A i j * (u i * v j) := by
  rw [deriv_keptDiskQuadratic_zero Finset.univ A hA]
  simp only [weightedGradient, mul_assoc]
  simp_rw [derivativeSlope_cancel (huv _)]
  simp only [quadraticGradient, derivativeCenter, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp [h]
  ring

end

end Tridisk
