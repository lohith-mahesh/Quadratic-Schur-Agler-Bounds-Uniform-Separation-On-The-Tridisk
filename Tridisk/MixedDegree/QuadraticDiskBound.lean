import Tridisk.MixedDegree.DiskQuadraticCurves
import Tridisk.MixedDegree.BlaschkeEstimates

/-! The strict quantitative improvement over the four-coordinate derivative bound. -/

namespace Tridisk

open Complex Metric
open scoped ComplexConjugate BigOperators

noncomputable def diskQuadraticBilinear {ι : Type*} [Fintype ι]
    (A : ι → ι → ℂ) (u v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * (u i * v j)

private theorem exists_derivative_rotation (w : ℂ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let r := conj w / (‖w‖ : ℂ)
  refine ⟨r, ?_, ?_⟩
  · rw [show r = _ by rfl, norm_div, norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hn]
  · have hnC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    dsimp only [r]
    rw [div_mul_eq_mul_div, mul_comm (conj w) w, Complex.mul_conj, ← Complex.sq_norm,
      Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hnC]

private theorem unitDisk_differentiableAt_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UnitDisk) : DifferentiableAt ℂ F 0 :=
  hF.differentiableAt (closedBall_mem_nhds _ zero_lt_one)

private theorem retainedQuadratic_cutoffTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (A : ι → ι → ℂ) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hK : ∀ i ∈ K, (9 / 20 : ℝ) ≤ ‖conj (a i) * b i‖)
    (hQ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖diskQuadratic A z‖ ≤ 1) :
    let F : ℂ → ℂ := fun z => diskQuadratic A (fun i => keptDiskMap K a b i z)
    let s := 1 - ‖deriv F 0‖
    0 ≤ s ∧ 1 ≤ diskReductionBound K.card s := by
  let F : ℂ → ℂ := fun z => diskQuadratic A (fun i => keptDiskMap K a b i z)
  let s := 1 - ‖deriv F 0‖
  let c (i : ι) := conj (a i) * b i
  have hD : DifferentiableOn ℂ F UnitDisk :=
    differentiableOn_diskQuadratic (differentiableOn_keptDiskMap K a b ha hb)
  have hnorm : ∀ z ∈ UnitDisk, ‖F z‖ ≤ 1 :=
    fun _ hz => keptDiskQuadratic_norm_le K A a b ha hb hQ hz
  have hc (i : ι) : ‖c i‖ < 1 := by
    rw [show c i = conj (a i) * b i by rfl, norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans_lt (ha i)
  obtain ⟨r, hr, hrw⟩ := exists_derivative_rotation (deriv F 0)
  let R : ℂ → ℂ := fun z => r * F z
  have hR : DifferentiableOn ℂ R UnitDisk := (differentiableOn_const r).mul hD
  have hRn : ∀ z ∈ UnitDisk, ‖R z‖ ≤ 1 := by
    intro z hz
    dsimp [R]
    rw [norm_mul, hr, one_mul]
    exact hnorm z hz
  have hder : deriv R 0 = 1 - (s : ℂ) := by
    rw [show deriv R 0 = deriv (fun z => r * F z) 0 by rfl,
      deriv_const_mul r (unitDisk_differentiableAt_zero hD), hrw]
    simp [s]
  have hsPick := schwarzPick_at_zero (hR.mono ball_subset_closedBall) (fun z hz =>
    hRn _ ((mem_unitDisk_iff _).2 hz.le))
  have hs0 : 0 ≤ s := by
    have hsPick' := schwarzPick_at_zero (hD.mono ball_subset_closedBall) (fun z hz =>
      hnorm _ ((mem_unitDisk_iff _).2 hz.le))
    dsimp only [s]
    linarith only [hsPick', sq_nonneg ‖F 0‖]
  have hval : ‖R 0‖ ≤ Real.sqrt s := by
    have hderReal : ‖deriv R 0‖ = ‖deriv F 0‖ := by
      rw [show deriv R 0 = deriv (fun z => r * F z) 0 by rfl,
        deriv_const_mul r (unitDisk_differentiableAt_zero hD), norm_mul, hr, one_mul]
    rw [hderReal] at hsPick
    exact Real.le_sqrt_of_sq_le (by dsimp [s]; linarith only [hsPick])
  obtain ⟨G, hG, hG0, horth⟩ := diskQuadratic_orthogonal K A a b r ha hb
  have hgap := derivativeGap_of_boundaryOrthogonality hR
    (differentiableOn_retainedBlaschke K c (fun i _ => hc i)) hG
    (fun z hz => hRn z ((mem_unitDisk_iff _).2 ((mem_unitCircle_iff _).1 hz).le))
    (fun z hz => retainedBlaschke_norm_one K c (fun i _ => hc i) hz) hG0 horth hder hs0
  exact ⟨hs0, diskReductionBound_ge_one_of_blaschke_gap (fun i hi => ⟨hK i hi, hc i⟩) hs0
    (hgap.trans (add_le_add_right (mul_le_mul_of_nonneg_left hval (norm_nonneg _)) _))⟩

theorem bilinear_le_quadraticDiskBound (A : Fin 4 → Fin 4 → ℂ)
    (hA : ∀ i j, A i j = A j i) (u v : Fin 4 → ℂ)
    (huv : ∀ i, ‖u i‖^2+‖v i‖^2 ≤ 2)
    (hQ : ∀ z, (∀ i, ‖z i‖ ≤ 1) → ‖diskQuadratic A z‖ ≤ 1) :
    ‖diskQuadraticBilinear A u v‖ ≤ upperBound := by
  let a (i : Fin 4) := derivativeCenter (v i)
  let b (i : Fin 4) := derivativeSlope (u i) (v i)
  let c (i : Fin 4) := conj (a i) * b i
  let K : Finset (Fin 4) := Finset.univ.filter (fun i => (9 / 20 : ℝ) ≤ ‖c i‖)
  let F : ℂ → ℂ := fun z => diskQuadratic A (fun i => keptDiskMap Finset.univ a b i z)
  let Ft : ℂ → ℂ := fun z => diskQuadratic A (fun i => keptDiskMap K a b i z)
  let s := 1 - ‖deriv Ft 0‖
  have ha (i : Fin 4) : ‖a i‖ < 1 := derivativeCenter_norm_lt_one (huv i)
  have hb (i : Fin 4) : ‖b i‖ ≤ 1 := derivativeSlope_norm_le_one (huv i)
  have hK (i : Fin 4) (hi : i ∈ K) : (9 / 20 : ℝ) ≤ ‖c i‖ :=
    (Finset.mem_filter.mp hi).2
  have hd (i : Fin 4) (hi : i ∉ K) : ‖b i‖ ≤ discardedSlopeCap :=
    (discarded_derivativeSlope_lt (huv i) (lt_of_not_ge (fun h => hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))).le
  obtain ⟨_, hs⟩ := retainedQuadratic_cutoffTest K A a b ha hb hK hQ
  change 1 ≤ diskReductionBound K.card s at hs
  have hDef : 1 / 38000 ≤ 1 - ‖deriv F 0‖ := by
    by_cases hu : K = Finset.univ
    · have hc : K.card = 4 := by simp [hu]
      rw [hc] at hs
      have H : 1 / 38000 < s := deficit_lt_of_four_retained hs
      simpa [s, Ft, F, hu] using H.le
    · have hk : K.card ≤ 3 := by
        have HH : K.card < (Finset.univ : Finset (Fin 4)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).2 ⟨Finset.subset_univ _, hu⟩)
        exact Nat.le_of_lt_succ (by simpa using HH)
      have H : 1 / 475 < s := deficit_lt_of_atMostThree_retained hk hs
      have hLoss := retainedDerivative_deficit K b (weightedGradient A a) hb
        (weightedGradient_norm_sum_le_one A hA a ha hQ) hd
      have hLoss' : s ≤ 80 * (1 - ‖deriv F 0‖) := by
        change 1 - ‖deriv Ft 0‖ ≤ 80 * (1 - ‖deriv F 0‖)
        dsimp only [Ft, F]
        rw [deriv_keptDiskQuadratic_zero K A hA a b,
          deriv_keptDiskQuadratic_zero Finset.univ A hA a b]
        exact hLoss
      calc
        (1 : ℝ) / 38000 = (1 / 475) / 80 := by norm_num
        _ ≤ s / 80 := div_le_div_of_nonneg_right H.le (by norm_num)
        _ ≤ 1 - ‖deriv F 0‖ :=
          (div_le_iff₀ (by norm_num : (0 : ℝ) < 80)).2 (by simpa only [mul_comm] using hLoss')
  have he : deriv F 0 = ((4 / (3 * Real.sqrt 3) : ℝ) : ℂ) * diskQuadraticBilinear A u v :=
    deriv_fullQuadratic_scaled A hA u v huv
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hDef
  have hb0 : 0 < 3 * Real.sqrt 3 := by positivity
  have hl : (4 * ‖diskQuadraticBilinear A u v‖) / (3 * Real.sqrt 3) ≤ 1 - 1/38000 := by
    rw [mul_div_right_comm]
    linarith only [hDef]
  have H := (div_le_iff₀ hb0).1 hl
  unfold upperBound
  nlinarith only [H]

end Tridisk
