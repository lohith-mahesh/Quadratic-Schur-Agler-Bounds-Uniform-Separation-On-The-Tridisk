import Tridisk.UniformQuotient.BuildLocalizedDatum
import Tridisk.UniformQuotient.StrictWitnessFromRay
import Tridisk.UniformQuotient.UniformDilation
import Tridisk.UniformQuotient.StrictRescale
import Tridisk.UniformQuotient.UnitBallApproximation
import Tridisk.UniformQuotient.RationalDiskEvaluation
import Tridisk.UniformQuotient.DiskWindow
import Tridisk.UniformQuotient.LowDimensionalClosure

/-! # Uniform quotient separation on the polydisk -/

open Filter Set Complex Metric
open scoped ComplexConjugate ENNReal

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

private theorem localizedDatum_exists {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (n : ℕ) :
    Nonempty (LocalizedDatum d i n) := by
  obtain ⟨H, hn, hi, hc, T, hT, f, hf, hfEval⟩ :=
    strict_holomorphic_evaluation_unbounded hd ((n : ℝ) + 1)
  letI := hn
  letI := hi
  letI := hc
  have hMlarge : (n : ℝ) + 1 < ‖strictEvaluation T hT‖ :=
    hfEval.trans_le ((strictEvaluation T hT).unit_le_opNorm f hf)
  have hM₀ : 0 < ‖strictEvaluation T hT‖ :=
    (by positivity : 0 < (n : ℝ) + 1).trans hMlarge
  obtain ⟨b, hb, hbT, hS, hB⟩ := exists_rescale_eval_le_double T hT hM₀
  let S := rescaleTuple T b (zero_le_one.trans hb.le) (fun j ↦ (hbT j).le)
  let ρ := b⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hb)
  have hρ' : ρ < 1 := inv_lt_one_of_one_lt₀ hb
  let scaleMap : PolydiskMap d d := radialPolydiskMap ρ hρ hρ'
  have hscale : ∀ g, strictEvaluation T hT g = strictEvaluation S hS (scaleMap.pullback g) :=
    fun g ↦ (strictEvaluation_rescale_consistent T hT b hb (fun j ↦ (hbT j).le) hS g).symm
  obtain ⟨p, hp, hnorming⟩ := exists_unit_polynomial_eval_above T hT
    (C := (1 - peakBudget n) * ‖strictEvaluation T hT‖)
    (mul_nonneg (sub_nonneg.mpr ((peakBudget_le n).trans (by norm_num))) hM₀.le)
    (by simpa only [one_mul] using
      mul_lt_mul_of_pos_right (sub_lt_self 1 (peakBudget_pos n)) hM₀)
  obtain ⟨r, hr, hwindow⟩ := exists_encodingPeak_window n
  let τ := min r (separatedPeak n).radius
  have hτ : 0 < τ := lt_min hr (separatedPeak n).radius_pos
  let ζ := (separatedPeak n).center
  have hζ : ‖ζ‖ = 1 := (separatedPeak n).center_norm
  obtain ⟨a, ha₀, ha₁, haWindow⟩ := exists_diskWindowMap_near_center hζ hρ.le hρ' hτ
  have ha : |a| < 1 := by simpa only [abs_of_nonneg ha₀] using ha₁
  have haNeg : |-a| < 1 := by simpa only [abs_neg] using ha
  have hζc : ‖conj ζ‖ = 1 := by simpa only [Complex.norm_conj] using hζ
  have hone : ‖(1 : ℂ)‖ = 1 := norm_one
  let ψ : PolydiskMap d d := phasedCoordinateShift ha hζ hone i
  let ψ' : PolydiskMap d d := phasedCoordinateShift haNeg hone hζc i
  have hInverse (z : OpenPolydisk d) : ψ'.mapOpen (ψ.mapOpen z) = z := by
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j
      simpa only [ψ, ψ', phasedCoordinateShift, singleCoordinateMap, PolydiskMap.mapOpen, if_pos rfl,
        one_mul, rotatedDiskShift, inverseRotatedDiskShift] using
        inverseRotatedDiskShift_left hζ ha (z := z.val i) (z.property i)
    · simp only [ψ, ψ', phasedCoordinateShift, singleCoordinateMap, PolydiskMap.mapOpen, if_neg h]
  obtain ⟨T', hT', hshift⟩ := phasedCoordinateShift_substitution ha hζ hone i T hT
  have hw (w : OpenPolydisk d) :
      let z := ψ.mapOpen (scaleMap.mapOpen w)
      z.val i ∈ (separatedPeak n).neighborhood ∧
      ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n := by
    let z := ψ.mapOpen (scaleMap.mapOpen w)
    have he : z.val i = diskWindowMap ζ a ((ρ : ℂ) * w.val i) := by
      simp only [z, ψ, scaleMap, phasedCoordinateShift, singleCoordinateMap, PolydiskMap.mapOpen,
        if_pos rfl, if_true, radialPolydiskMap, Pi.smul_apply, smul_eq_mul, one_mul, diskWindowMap, scalarDiskShift_formula]
    have hrw : ‖(ρ : ℂ) * w.val i‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (w.property i).le
    have hdist : dist (z.val i) ζ < τ := by
      rw [he]
      exact haWindow _ hrw
    have hdistR : dist (z.val i) (separatedPeak n).center < r :=
      hdist.trans_le (min_le_left _ _)
    exact ⟨mem_closedBall.mpr (hdist.le.trans (min_le_right _ _)),
      (hwindow _ (z.property i).le hdistR).1⟩
  exact exists_buildLocalizedDatum i n T S T' hT hS hT' ψ ψ' scaleMap
    hInverse hscale hshift
    (fun E _ _ _ A hA ↦ phasedCoordinateShift_substitution haNeg hone hζc i A hA)
    hw hM₀ ((le_add_of_nonneg_right zero_le_one).trans hMlarge.le) hB p hp hnorming.le

/-- In every dimension at least three the scalar-uniform quotient by the finite
Schur–Agler class contains a norm-one complemented, isometric copy of
bounded sequences modulo the null sequences and admits a representative at
distance one. The disk and bidisk cases are `uniformSAClosure_disk` and
`uniformSAClosure_bidisk`. -/
theorem uniform_quotient_separation {d : ℕ} (hd : 3 ≤ d) :
    HasNormOneQuotientCopy (finiteSchurAgler d) :=
  let i : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hd⟩
  separation_of_localized_data (fun n ↦ Classical.choice (localizedDatum_exists hd i n))

end Tridisk.UniformQuotient

