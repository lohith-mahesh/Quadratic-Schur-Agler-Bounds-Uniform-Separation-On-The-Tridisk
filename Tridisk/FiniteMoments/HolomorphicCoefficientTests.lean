import Tridisk.FiniteMoments.PolydiskTaylor
import Tridisk.FiniteMoments.StrictTaylorSummability
import Tridisk.Foundations.ScalarTests
import Tridisk.Foundations.TorusCoefficientBound

/-! The finite coefficient tests for a holomorphic function on a polydisk.
The supremum allows every strictly contractive commuting Hilbert-space tuple. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal

variable {d : ℕ}

/-- The Taylor coefficient indexed by a monomial exponent. -/
noncomputable def taylorCoefficient (f : HolomorphicPolydisk d) (a : Fin d →₀ ℕ) : ℂ :=
  (taylorBlocks f a.degree).coeff a

theorem cutoff_coeff_eq_taylorCoefficient (f : HolomorphicPolydisk d) (N : ℕ)
    (a : Fin d →₀ ℕ) (ha : a.degree ≤ N) :
    (homogeneousCutoff (N + 1) (taylorBlocks f)).coeff a = taylorCoefficient f a :=
  homogeneousCutoff_coefficient (taylorBlocks f) (taylorBlocks_homogeneous f) a
    (Nat.lt_succ_of_le ha)

theorem taylorBlocks_radialCoefficientBounds (f : HolomorphicPolydisk d) :
    HasRadialCoefficientBounds (taylorBlocks f) := by
  intro s hs hs1
  obtain ⟨C, hC, h⟩ := taylorBlocks_cauchy_bound f s hs hs1
  refine ⟨C, hC, fun n a => ?_⟩
  exact coefficient_norm_le_of_torus_bound _ _ (div_nonneg hC (pow_nonneg hs.le n))
    (fun z => h n ⟨z.val, torus_subset_closedPolydisk d z.property⟩)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The norm-convergent strict operator Taylor evaluation. -/
noncomputable def evaluateHolomorphic (f : HolomorphicPolydisk d) (T : ContractionTuple d E) :
    Operator E := ∑' n, evaluate (taylorBlocks f n) T

theorem evaluateHolomorphic_norm_summable (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    Summable fun n => ‖evaluate (taylorBlocks f n) T‖ :=
  strict_evaluation_norm_summable _ (taylorBlocks_homogeneous f)
    (taylorBlocks_radialCoefficientBounds f) T hT

theorem evaluateHolomorphic_hasSum [CompleteSpace E] (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    HasSum (fun n => evaluate (taylorBlocks f n) T) (evaluateHolomorphic f T) :=
  (evaluateHolomorphic_norm_summable f T hT).of_norm.hasSum

noncomputable def holomorphicScalarNorm (f : HolomorphicPolydisk d) : ℝ≥0∞ :=
  ⨆ z : OpenPolydisk d, ENNReal.ofReal ‖f z.val‖

noncomputable def holomorphicSchurAglerNorm (f : HolomorphicPolydisk d) : ℝ≥0∞ :=
  strictTaylorBlockNorm (taylorBlocks f)

/-- The degree-`N` coefficient vector in this test consists of the actual
Taylor coefficients with total degree at most `N`. -/
noncomputable def holomorphicCoefficientTest (f : HolomorphicPolydisk d) (N : ℕ) : ℝ≥0∞ :=
  finiteCoefficientTest N (homogeneousCutoff (N + 1) (taylorBlocks f))

theorem evaluateHolomorphic_eq_cutoff_of_nilpotent (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) {N : ℕ} (hT : JointlyNilpotent T N) :
    evaluateHolomorphic f T = evaluate (homogeneousCutoff (N + 1) (taylorBlocks f)) T :=
  (evaluate_homogeneousCutoff_eq_tsum_of_nilpotent (taylorBlocks f)
    (taylorBlocks_homogeneous f) T hT (Nat.lt_succ_self N)).symm

/-- At a fixed cutoff the Gram maximum is the attained largest norm among
jointly nilpotent tuples of that order, allowing contractions of norm one. -/
theorem holomorphicCoefficientTest_nilpotent_max (f : HolomorphicPolydisk d) (N : ℕ) :
    ∃ (G : Gram d N) (hG : IsFeasibleGram G),
      (∀ H : Gram d N, IsFeasibleGram H →
        gramEnergy H (polynomialVector N (homogeneousCutoff (N + 1) (taylorBlocks f))) ≤
        gramEnergy G (polynomialVector N (homogeneousCutoff (N + 1) (taylorBlocks f)))) ∧
      ENNReal.ofReal ‖evaluateHolomorphic f (gramTuple hG)‖ = holomorphicCoefficientTest f N ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
        (T : ContractionTuple d E'), JointlyNilpotent T N →
          ENNReal.ofReal ‖evaluateHolomorphic f T‖ ≤ holomorphicCoefficientTest f N := by
  let p := homogeneousCutoff (N + 1) (taylorBlocks f)
  obtain ⟨G, hG, hmax, hnorm, hbound⟩ := nilpotent_norm_max N p
  have he : holomorphicCoefficientTest f N =
      ENNReal.ofReal (Real.sqrt (gramEnergy G (polynomialVector N p))) := by
    change finiteCoefficientTest N p = _
    apply le_antisymm
    · exact iSup_le fun H => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmax H.val H.property))
    · exact le_iSup (fun H : {K : Gram d N // IsFeasibleGram K} =>
        ENNReal.ofReal (Real.sqrt (gramEnergy H.val (polynomialVector N p)))) ⟨G, hG⟩
  refine ⟨G, hG, hmax, ?_, fun E' _ _ T hT => ?_⟩
  · rw [evaluateHolomorphic_eq_cutoff_of_nilpotent f (gramTuple hG) (hilbertWord_eq_zero hG), he, ← hnorm]
  · rw [evaluateHolomorphic_eq_cutoff_of_nilpotent f T hT, he]
    exact ENNReal.ofReal_le_ofReal (hbound E' T hT)

/-- Proposition 2.1 for holomorphic functions, including extended-valued norms. -/
theorem holomorphicSchurAglerNorm_eq_iSup_coefficientTest (f : HolomorphicPolydisk d) :
    holomorphicSchurAglerNorm f = ⨆ N, holomorphicCoefficientTest f N :=
  strictTaylorBlockNorm_eq_iSup_finiteCoefficientTest _ (taylorBlocks_homogeneous f)
    (taylorBlocks_radialCoefficientBounds f)

theorem exists_holomorphicCoefficientTest_gt (f : HolomorphicPolydisk d) {c : ℝ≥0∞}
    (hc : c < holomorphicSchurAglerNorm f) : ∃ N, c < holomorphicCoefficientTest f N :=
  exists_finiteCoefficientTest_gt_of_strictTaylorBlockNorm _ (taylorBlocks_homogeneous f)
    (taylorBlocks_radialCoefficientBounds f) hc

theorem evaluateHolomorphic_scalarTuple (f : HolomorphicPolydisk d) {z : ClosedPolydisk d}
    (hz : z.val ∈ OpenPolydisk d) :
    evaluateHolomorphic f (scalarTuple z) = scalarOperator (f z.val) := by
  let L : ℂ →L[ℂ] Operator ℂ := ContinuousLinearMap.toSpanSingleton ℂ 1
  have hL (a : ℂ) : L a = scalarOperator a :=
    (Algebra.algebraMap_eq_smul_one a).symm
  have h := (hasSum_taylorBlocks f hz).mapL L
  simpa only [hL, ← evaluate_scalarTuple, evaluateHolomorphic] using h.tsum_eq

theorem evaluateHolomorphic_le_schurAglerNorm [CompleteSpace E] (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    ENNReal.ofReal ‖evaluateHolomorphic f T‖ ≤ holomorphicSchurAglerNorm f :=
  evaluation_le_strictTaylorBlockNorm (taylorBlocks f) T hT

set_option maxHeartbeats 1000000 in
theorem holomorphicScalarNorm_le_schurAglerNorm (f : HolomorphicPolydisk d) :
    holomorphicScalarNorm f ≤ holomorphicSchurAglerNorm f := by
  change (⨆ z : OpenPolydisk d, ENNReal.ofReal ‖f z.val‖) ≤ _
  refine iSup_le fun z => ?_
  let w : ClosedPolydisk d := ⟨z.val, fun i => (z.property i).le⟩
  have he : evaluateHolomorphic f (scalarTuple w) = scalarOperator (f z.val) :=
    evaluateHolomorphic_scalarTuple f (z := w) z.property
  have hnorm : ‖evaluateHolomorphic f (scalarTuple w)‖ = ‖f z.val‖ :=
    (congrArg norm he).trans (scalarOperator_norm (f z.val))
  exact (congrArg ENNReal.ofReal hnorm.symm).le.trans
    (evaluateHolomorphic_le_schurAglerNorm f (scalarTuple w) (scalarTuple_strict w z.property))

end Tridisk.FiniteMoments
