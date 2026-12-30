import Tridisk.UniformQuotient.PolydiskPullback
import Tridisk.MixedDegree.DiskMobius
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Scalar disk automorphisms and their action on a single polydisk coordinate -/

open Complex Set Metric
open scoped ComplexConjugate Topology

noncomputable section

namespace Tridisk.UniformQuotient

private theorem realParamNorm {a : ℝ} (ha : |a| < 1) : ‖(a : ℂ)‖ < 1 := by
  rwa [Complex.norm_real, Real.norm_eq_abs]

/-- The elementary real-parameter disk automorphism. -/
def scalarDiskShift (a : ℝ) (z : ℂ) : ℂ := diskMobius (a : ℂ) 1 z

theorem scalarDiskShift_formula (a : ℝ) (z : ℂ) :
    scalarDiskShift a z = ((a : ℂ) + z) / (1 + (a : ℂ) * z) := by
  simp [scalarDiskShift, diskMobius]

theorem scalarDiskShift_strict {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖scalarDiskShift a z‖ < 1 :=
  diskMobius_norm_lt_one (realParamNorm ha) (by simp) hz

theorem scalarDiskShift_analyticAt {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (scalarDiskShift a) z := by
  apply DifferentiableOn.analyticAt (differentiableOn_diskMobius (realParamNorm ha) (by simp))
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) ball_subset_closedBall

theorem scalarDiskShift_inverse {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    scalarDiskShift (-a) (scalarDiskShift a z) = z := by
  let α := (a : ℂ)
  let D := 1 + α * z
  have hD : D ≠ 0 := by
    simpa [D, α] using diskMobius_denom_ne_zero (realParamNorm ha) (b := 1) (by simp) hz.le
  have ha' : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((sq_lt_one_iff_abs_lt_one a).mpr ha))
  have hα : (1 : ℂ) - α ^ 2 ≠ 0 := by dsimp [α]; exact_mod_cast ha'
  simp only [scalarDiskShift_formula, Complex.ofReal_neg]
  change (-α + (α + z) / D) / (1 + (-α) * ((α + z) / D)) = z
  have h₁ : -α + (α + z) / D = ((1 - α ^ 2) * z) / D := by
    field_simp [hD]
    dsimp [D]
    ring
  have h₂ : 1 + (-α) * ((α + z) / D) = (1 - α ^ 2) / D := by
    field_simp [hD]
    dsimp [D]
    ring
  rw [h₁, h₂]
  field_simp [hα, hD]

private theorem phase_inverse {ζ : ℂ} (hζ : ‖ζ‖ = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
  norm_num

/-- The forward scalar map rotating the shifted disk to a chosen boundary center. -/
def rotatedDiskShift (ζ : ℂ) (a : ℝ) (z : ℂ) : ℂ := ζ * scalarDiskShift a z

/-- The inverse scalar map, with the inverse rotation applied first. -/
def inverseRotatedDiskShift (ζ : ℂ) (a : ℝ) (z : ℂ) : ℂ := scalarDiskShift (-a) (conj ζ * z)

theorem rotatedDiskShift_strict {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖rotatedDiskShift ζ a z‖ < 1 := by
  simpa only [rotatedDiskShift, norm_mul, hζ, one_mul] using scalarDiskShift_strict ha hz

theorem inverseRotatedDiskShift_strict {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖inverseRotatedDiskShift ζ a z‖ < 1 :=
  scalarDiskShift_strict (by simpa only [abs_neg] using ha)
    (by simpa only [norm_mul, Complex.norm_conj, hζ, one_mul] using hz)

theorem inverseRotatedDiskShift_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : inverseRotatedDiskShift ζ a (rotatedDiskShift ζ a z) = z := by
  simp only [inverseRotatedDiskShift, rotatedDiskShift, ← mul_assoc, phase_inverse hζ, one_mul]
  exact scalarDiskShift_inverse ha hz

theorem inverseRotatedDiskShift_right {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : rotatedDiskShift ζ a (inverseRotatedDiskShift ζ a z) = z := by
  have hc : ‖conj ζ * z‖ < 1 := by simpa only [norm_mul, Complex.norm_conj, hζ, one_mul] using hz
  have hi := scalarDiskShift_inverse (a := -a) (by simpa only [abs_neg] using ha) hc
  rw [neg_neg] at hi
  rw [rotatedDiskShift, inverseRotatedDiskShift, hi, ← mul_assoc, mul_comm ζ, phase_inverse hζ, one_mul]

theorem rotatedDiskShift_analyticAt {ζ : ℂ} {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ (rotatedDiskShift ζ a) z :=
  analyticAt_const.mul (scalarDiskShift_analyticAt ha hz)

theorem inverseRotatedDiskShift_analyticAt {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (inverseRotatedDiskShift ζ a) z := by
  have hc : ‖conj ζ * z‖ < 1 := by simpa only [norm_mul, Complex.norm_conj, hζ, one_mul] using hz
  exact (scalarDiskShift_analyticAt (by simpa only [abs_neg] using ha) hc).comp
    (analyticAt_const.mul analyticAt_id)

open FiniteMoments

/-- Apply a scalar holomorphic disk map in one coordinate of an open polydisk. -/
def singleCoordinateMap {d : ℕ} (i : Fin d) (U : ℂ → ℂ)
    (hU : ∀ z, ‖z‖ < 1 → ‖U z‖ < 1)
    (ha : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ U z) : PolydiskMap d d where
  toFun z j := if j = i then U (z i) else z j
  analytic := fun z hz ↦ analyticAt_pi_iff.mpr fun j ↦ by
    by_cases h : j = i
    · have hi := AnalyticAt.comp' (f := fun w : Coordinates d => w i) (g := U) (x := z)
        (ha (z i) (hz i)) ((ContinuousLinearMap.proj i : Coordinates d →L[ℂ] ℂ).analyticAt z)
      simpa only [h, if_pos rfl] using hi
    · exact by simpa only [if_neg h] using
        (ContinuousLinearMap.proj j : Coordinates d →L[ℂ] ℂ).analyticAt z
  mapsTo := fun z hz j ↦ by
    by_cases h : j = i
    · simpa [h] using hU (z i) (hz i)
    · simpa [h] using hz j

/-- Applying two inverse scalar coordinate maps gives the original polydisk point. -/
theorem singleCoordinateMap_inverse {d : ℕ} (i : Fin d) (U V : ℂ → ℂ)
    (hU : ∀ z, ‖z‖ < 1 → ‖U z‖ < 1) (hUa : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ U z)
    (hV : ∀ z, ‖z‖ < 1 → ‖V z‖ < 1) (hVa : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ V z)
    (h : ∀ z, ‖z‖ < 1 → V (U z) = z) (z : OpenPolydisk d) :
    (singleCoordinateMap i V hV hVa).mapOpen ((singleCoordinateMap i U hU hUa).mapOpen z) = z := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · simp [singleCoordinateMap, PolydiskMap.mapOpen, hj, h _ (z.property i)]
  · simp [singleCoordinateMap, PolydiskMap.mapOpen, hj]

end Tridisk.UniformQuotient

