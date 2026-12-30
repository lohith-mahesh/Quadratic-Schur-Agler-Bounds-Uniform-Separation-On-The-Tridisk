import Tridisk.UniformQuotient.ControlledBlocks
import Tridisk.FiniteMoments.PolydiskTaylor
import Tridisk.Foundations.TorusCoefficientBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Normally convergent series on a finite polydisk

Expand each summand at the origin and control the norm of explicit
multilinear representatives. Absolute summability justifies interchanging
the summand and homogeneous-degree indices.
-/

open Filter Set
open scoped Topology ENNReal NNReal

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

private def diagonalEvaluation (n : ℕ) (z : Coordinates d) :
    (ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Coordinates d) ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L (fun _ ↦ z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } (‖z‖ ^ n)
    (fun L ↦ by simpa [Finset.prod_const, mul_comm] using L.le_opNorm (fun _ ↦ z))

private theorem summable_half_majorant (d : ℕ) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ d * (1 / 2 : ℝ) ^ k) := by
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ d * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
  have hs' := (hs.comp_injective Nat.succ_injective).mul_left (2 : ℝ)
  convert hs' using 1
  funext k
  change (k + 1 : ℝ) ^ d * (1 / 2 : ℝ) ^ k =
    2 * (((k + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + 1))
  rw [Nat.cast_succ, pow_succ]
  ring

set_option maxHeartbeats 350000 in
/-- A summable scalar majorant on the half polydisk suffices for analyticity
of the sum in a neighborhood of zero. -/
theorem analyticAt_zero_tsum_of_polydisk_bound
    (f : ℕ → HolomorphicPolydisk d) (b : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hS : Summable b)
    (hbound : ∀ j (z : Coordinates d), (∀ i, ‖z i‖ ≤ 1 / 2) → ‖f j z‖ ≤ b j) :
    AnalyticAt ℂ (fun z ↦ ∑' j, f j z) (0 : Coordinates d) := by
  let A (j n : ℕ) := normControlledBlock (taylorBlocks (f j) n) (taylorBlocks_homogeneous (f j) n)
  let u (n : ℕ) : ℝ := (n + 1 : ℝ) ^ d * 2 ^ n
  let v (n : ℕ) : ℝ := (n + 1 : ℝ) ^ d * (1 / 2 : ℝ) ^ n
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hv (n : ℕ) : 0 ≤ v n := by dsimp [v]; positivity
  have hsu : Summable v := summable_half_majorant d
  have hratio (n : ℕ) : u n * (1 / 4 : ℝ) ^ n = v n := by
    dsimp [u, v]
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hA (j n : ℕ) : ‖A j n‖ ≤ b j * u n := by
    have hc (a : Fin d →₀ ℕ) : ‖(taylorBlocks (f j) n).coeff a‖ ≤ b j / (1 / 2 : ℝ) ^ n :=
      coefficient_norm_le_of_torus_bound _ _ (div_nonneg (hb j) (by positivity)) (fun z ↦
        taylorBlocks_cauchy_bound_of_bound (f j) (by norm_num) (by norm_num) (hbound j) n
          ⟨z.val, torus_subset_closedPolydisk d z.property⟩)
    refine (normControlledBlock_coeff_bound _ _ (div_nonneg (hb j) (by positivity)) hc).trans_eq ?_
    rw [div_eq_mul_inv, ← inv_pow]
    norm_num [u]
    <;> ring
  have hAn (n : ℕ) : Summable (fun j ↦ ‖A j n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hA j n) (hS.mul_right (u n))
  let P : FormalMultilinearSeries ℂ (Coordinates d) ℂ := fun n ↦ ∑' j, A j n
  let B := ∑' j, b j
  have hB : 0 ≤ B := tsum_nonneg hb
  have hP (n : ℕ) : ‖P n‖ ≤ B * u n := by
    refine (norm_tsum_le_tsum_norm (hAn n)).trans ?_
    exact ((hAn n).tsum_le_tsum (fun j ↦ hA j n) (hS.mul_right (u n))).trans_eq
      (hS.tsum_mul_right (u n))
  let R : ℝ≥0 := 1 / 4
  have hRn : (R : ℝ) = 1 / 4 := by norm_num [R]
  have hR : (R : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound (B * ∑' n, v n) fun n ↦ ?_
    rw [hRn]
    calc
      ‖P n‖ * (1 / 4 : ℝ) ^ n ≤ (B * u n) * (1 / 4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hP n) (by positivity)
      _ = B * v n := by rw [mul_assoc, hratio]
      _ ≤ B * ∑' n, v n := mul_le_mul_of_nonneg_left (hsu.le_tsum n (fun i _ ↦ hv i)) hB
  refine ⟨P, ⟨R, hR, by norm_num [R], ?_⟩⟩
  intro z hz
  have hzR : ‖z‖ < (1 / 4 : ℝ) := by
    rw [mem_emetric_ball_zero_iff, enorm_lt_coe] at hz
    rw [← hRn]
    exact_mod_cast hz
  have hzU : z ∈ OpenPolydisk d := fun i ↦
    (norm_le_pi_norm z i).trans_lt (hzR.trans (by norm_num))
  let C (j n : ℕ) : ℂ := A j n (fun _ ↦ z)
  have hC (j n : ℕ) : ‖C j n‖ ≤ b j * v n := by
    calc
      _ ≤ ‖A j n‖ * ‖z‖ ^ n := by simpa [C, Finset.prod_const] using (A j n).le_opNorm (fun _ ↦ z)
      _ ≤ (b j * u n) * (1 / 4 : ℝ) ^ n :=
        mul_le_mul (hA j n) (pow_le_pow_left₀ (norm_nonneg _) hzR.le _)
          (by positivity) (mul_nonneg (hb j) (hu n))
      _ = _ := by rw [mul_assoc, hratio]
  have hprod : Summable (fun p : ℕ × ℕ ↦ b p.1 * v p.2) := by
    apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hb p.1) (hv p.2))).mpr
    refine ⟨fun j ↦ hsu.mul_left (b j), ?_⟩
    simp_rw [hsu.tsum_mul_left]
    exact hS.mul_right (∑' n, v n)
  have hAbs : Summable (fun p : ℕ × ℕ ↦ ‖C p.1 p.2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hC p.1 p.2) hprod
  have hCs (j : ℕ) : (∑' n, C j n) = f j z := by
    simpa only [C, A, normControlledBlock_diag] using (hasSum_taylorBlocks (f j) hzU).tsum_eq
  have hPC (n : ℕ) : P n (fun _ ↦ z) = ∑' j, C j n := by
    exact (diagonalEvaluation n z).map_tsum (hAn n).of_norm
  have hNormP : Summable (fun n ↦ ‖P n (fun _ ↦ z)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsu.mul_left B)
    calc
      _ ≤ ‖P n‖ * ‖z‖ ^ n := by simpa [Finset.prod_const] using (P n).le_opNorm (fun _ ↦ z)
      _ ≤ (B * u n) * (1 / 4 : ℝ) ^ n :=
        mul_le_mul (hP n) (pow_le_pow_left₀ (norm_nonneg _) hzR.le _) (by positivity)
          (mul_nonneg hB (hu n))
      _ = _ := by rw [mul_assoc, hratio]
  have hC_uncurry : Summable (Function.uncurry C) := hAbs.of_norm
  have hEq : (∑' n, P n (fun _ ↦ z)) = ∑' j, f j z := by
    calc
      _ = ∑' n, ∑' j, C j n := tsum_congr hPC
      _ = ∑' j, ∑' n, C j n := Summable.tsum_comm (f := C) hC_uncurry
      _ = _ := tsum_congr hCs
  rw [zero_add, ← hEq]
  exact hNormP.of_norm.hasSum

/-- A locally summable majorant on every smaller closed polydisk gives an analytic sum. -/
theorem analyticOnNhd_tsum_of_polydisk_bounds
    (f : ℕ → HolomorphicPolydisk d)
    (hbound : ∀ r : ℝ, 0 < r → r < 1 → ∃ b : ℕ → ℝ,
      (∀ j, 0 ≤ b j) ∧ Summable b ∧
      ∀ j (z : Coordinates d), (∀ i, ‖z i‖ ≤ r) → ‖f j z‖ ≤ b j) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' j, f j z) (OpenPolydisk d) := by
  intro x hx
  have hnorm : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hx
  let r := (1 + ‖x‖) / 2
  let q := (1 - ‖x‖) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs (y : Coordinates d) (hy : ‖y‖ ≤ 1) : ‖x + (q : ℂ) • y‖ ≤ r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    calc
      _ ≤ ‖x‖ + q := add_le_add_left (mul_le_of_le_one_right hq.le hy) _
      _ = _ := by dsimp [r, q]; ring
  let g (j : ℕ) : HolomorphicPolydisk d :=
    ⟨fun y ↦ f j (x + (q : ℂ) • y), fun y hy ↦ by
      have ha : AnalyticAt ℂ (fun z : Coordinates d ↦ x + (q : ℂ) • z) y :=
        analyticAt_const.add ((analyticAt_id : AnalyticAt ℂ (id : Coordinates d → Coordinates d) y).const_smul
          (c := (q : ℂ)))
      have hb : AnalyticAt ℂ (f j) (x + (q : ℂ) • y) :=
        (f j).analytic _ (fun i ↦ (norm_le_pi_norm _ i).trans_lt
          ((hs y ((pi_norm_lt_iff zero_lt_one).mpr hy).le).trans_lt hr'))
      exact AnalyticAt.comp (f := fun z : Coordinates d ↦ x + (q : ℂ) • z) hb ha⟩
  obtain ⟨b, hb, hS, hle⟩ := hbound r hr hr'
  have hg := analyticAt_zero_tsum_of_polydisk_bound g b hb hS (fun j z hz ↦
    hle j _ (fun i ↦ (norm_le_pi_norm _ i).trans
      (hs z ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (fun k ↦ (hz k).trans (by norm_num))))))
  let t (y : Coordinates d) : Coordinates d := (q : ℂ)⁻¹ • (y - x)
  have ht : AnalyticAt ℂ t x :=
    ((analyticAt_id : AnalyticAt ℂ (id : Coordinates d → Coordinates d) x).sub
      analyticAt_const).const_smul (c := (q : ℂ)⁻¹)
  have htx : t x = 0 := by simp [t]
  have hc : AnalyticAt ℂ ((fun z ↦ ∑' j, g j z) ∘ t) x := by
    apply AnalyticAt.comp _ ht
    rwa [htx]
  have heq : ((fun z ↦ ∑' j, g j z) ∘ t) = fun y ↦ ∑' j, f j y := by
    funext y
    change (∑' j, f j (x + (q : ℂ) • ((q : ℂ)⁻¹ • (y - x)))) = ∑' j, f j y
    have ht' : x + (q : ℂ) • ((q : ℂ)⁻¹ • (y - x)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hq', one_smul]
      abel
    rw [ht']
  exact heq ▸ hc


end
end Tridisk.UniformQuotient

