import Tridisk.ContactGeometry.ContinuousSquareGauge
import Tridisk.ContactGeometry.GaugeQuadraticData

/-! The normalizing coefficients vary continuously at the equilateral
polynomial. In a neighborhood they have real square coefficients and
fix the real supporting value. -/

namespace Tridisk.ContactGeometry

open scoped Topology

abbrev QuadraticData := ℂ × (Fin 3 → ℂ) × Matrix (Fin 3) (Fin 3) ℂ

noncomputable def equilateralData : QuadraticData :=
  (0, 0, symmetricCoefficients (alpha : ℂ) (-1))

noncomputable def dataPhase (p : QuadraticData) (i : Fin 3) : ℂ :=
  squareGauge (p.2.2 i i)

noncomputable def phaseAdjusted (p : QuadraticData) : Matrix (Fin 3) (Fin 3) ℂ :=
  phaseMatrix (dataPhase p) p.2.2

noncomputable def dataScale (p : QuadraticData) : ℝ :=
  localGaugeScale (quadraticPolynomial (phaseAdjusted p))

noncomputable def adjustedData (p : QuadraticData) : QuadraticData :=
  ((dataScale p : ℂ)*p.1,
    fun i => (dataScale p : ℂ)*dataPhase p i*p.2.1 i,
    fun i j => (dataScale p : ℂ)*phaseAdjusted p i j)

private theorem alpha_pos : 0 < alpha := by linarith only [alpha_bounds.1]

theorem equilateralData_phase : dataPhase equilateralData = 1 := by
  funext i
  simpa only [dataPhase, equilateralData, symmetricCoefficients, if_pos rfl, Pi.one_apply]
    using squareGauge_ofReal alpha_pos

theorem equilateralData_adjustedMatrix : phaseAdjusted equilateralData = equilateralData.2.2 := by
  ext i j
  simp [phaseAdjusted, equilateralData_phase, phaseMatrix]

theorem equilateralData_scale : dataScale equilateralData = 1 := by
  rw [dataScale, equilateralData_adjustedMatrix]
  exact localGaugeScale_equilateral

theorem adjustedData_equilateral : adjustedData equilateralData = equilateralData := by
  simp [adjustedData,equilateralData_scale,equilateralData_phase,equilateralData_adjustedMatrix]

theorem continuousAt_dataPhase (i : Fin 3) :
    ContinuousAt (fun p => dataPhase p i) equilateralData := by
  have h : Continuous (fun p : QuadraticData => p.2.2 i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hg : ContinuousAt squareGauge (equilateralData.2.2 i i) := by
    simpa only [equilateralData,symmetricCoefficients,if_pos rfl] using
      (continuousAt_squareGauge_ofReal (s := alpha) alpha_pos)
  exact ContinuousAt.comp' (f := fun p : QuadraticData => p.2.2 i i) hg h.continuousAt

private theorem continuousAt_phaseAdjusted (i j : Fin 3) :
    ContinuousAt (fun p => phaseAdjusted p i j) equilateralData :=
  ((continuousAt_dataPhase i).mul (continuousAt_dataPhase j)).mul
    (((continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).continuousAt)

private theorem continuousAt_supportingAdjusted :
    ContinuousAt (fun p => (supportingFunctional (quadraticPolynomial (phaseAdjusted p))).re)
      equilateralData :=
  continuousAt_quadraticSupporting _ _ continuousAt_phaseAdjusted

private theorem supportingAdjusted_equilateral :
    (supportingFunctional (quadraticPolynomial (phaseAdjusted equilateralData))).re =
      equilateralSize := by
  rw [equilateralData_adjustedMatrix]
  change (supportingFunctional equilateralPolynomial).re = _
  rw [supportingFunctional_norming,Complex.ofReal_re]

theorem continuousAt_dataScale : ContinuousAt dataScale equilateralData := by
  exact ((continuousAt_const (y := equilateralSize)).div continuousAt_supportingAdjusted
    (by rw [supportingAdjusted_equilateral]; exact equilateralSize_pos.ne'))

theorem continuousAt_adjustedData : ContinuousAt adjustedData equilateralData := by
  have ht := Complex.continuous_ofReal.continuousAt.comp continuousAt_dataScale
  refine (ht.mul continuous_fst.continuousAt).prodMk ?_
  refine (continuousAt_pi.2 fun i => ?_).prodMk (continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => ht.mul (continuousAt_phaseAdjusted i j))
  exact (ht.mul (continuousAt_dataPhase i)).mul
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt)

theorem data_normalization_near :
    ∀ᶠ p in 𝓝 equilateralData,
      (∀ i, ‖dataPhase p i‖ = 1) ∧ 0 < dataScale p ∧
      (∀ i, ((adjustedData p).2.2 i i).im = 0) ∧
      (supportingFunctional (quadraticPolynomial (adjustedData p).2.2)).re =
        equilateralSize := by
  have h i : ∀ᶠ p in 𝓝 equilateralData, ‖dataPhase p i‖ = 1 ∧
      (dataPhase p i)^2*p.2.2 i i = (‖p.2.2 i i‖ : ℂ) := by
    have h : Continuous (fun p : QuadraticData => p.2.2 i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have h' : ∀ᶠ z in 𝓝 (equilateralData.2.2 i i),
        ‖squareGauge z‖ = 1 ∧ (squareGauge z)^2*z = (‖z‖ : ℂ) := by
      simpa only [equilateralData,symmetricCoefficients,if_pos rfl] using
        (squareGauge_spec_near_ofReal (s := alpha) alpha_pos)
    exact Filter.Tendsto.eventually (h.continuousAt (x := equilateralData)) h'
  have hn := continuousAt_supportingAdjusted.eventually_mem (s := Set.Ioi 0)
    (Ioi_mem_nhds (show 0 < (supportingFunctional
      (quadraticPolynomial (phaseAdjusted equilateralData))).re by
        rw [supportingAdjusted_equilateral]; exact equilateralSize_pos))
  filter_upwards [Filter.eventually_all.2 h,hn] with p hp ht
  refine ⟨fun i => (hp i).1,localGaugeScale_pos ht,fun i => ?_,?_⟩
  · change ((dataScale p : ℂ)*(dataPhase p i*dataPhase p i*p.2.2 i i)).im = 0
    rw [← pow_two,(hp i).2,← Complex.ofReal_mul,Complex.ofReal_im]
  · change (supportingFunctional (quadraticPolynomial (fun i j =>
      (dataScale p : ℂ)*phaseAdjusted p i j))).re = _
    rw [quadraticPolynomial_scale]
    exact localGaugeScale_normalizes ht

end Tridisk.ContactGeometry
