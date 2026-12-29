import Tridisk.FiniteMoments.FejerSeries
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Strict contraction tests for norm-summable series

Scaling a nilpotent tuple preserves its nilpotence order. Its homogeneous
operator series is therefore a fixed polynomial cutoff along the whole
radial path, including at its endpoint.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem radial_operator_bound (A : Operator E) (hA : ‖A‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) • A‖ ≤ r := by
  calc
    _ ≤ ‖(r : ℂ)‖ * ‖A‖ := norm_smul_le _ _
    _ = r * ‖A‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    _ ≤ r := mul_le_of_le_one_right hr hA

private noncomputable def radialTuple (T : ContractionTuple d E) (r : ℝ)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : ContractionTuple d E where
  operator i := (r : ℂ) • T.operator i
  contractive i := (radial_operator_bound (T.operator i) (T.contractive i) hr.1).trans hr.2.le
  commutes i j := by
    change ((r : ℂ) • T.operator i) * ((r : ℂ) • T.operator j) =
      ((r : ℂ) • T.operator j) * ((r : ℂ) • T.operator i)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, (T.commutes i j).eq]

private theorem radialTuple_strict (T : ContractionTuple d E) (r : ℝ)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) : ‖(radialTuple T r hr).operator i‖ < 1 :=
  (radial_operator_bound (T.operator i) (T.contractive i) hr.1).trans_lt hr.2

private theorem radialWord (T : ContractionTuple d E) (r : ℝ)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin d)) :
    (w.map (radialTuple T r hr).operator).prod =
      (r : ℂ) ^ w.length • (w.map T.operator).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    change ((r : ℂ) • T.operator i) * ((r : ℂ) ^ w.length • (w.map T.operator).prod) = _
    rw [smul_mul_smul_comm, pow_succ']

private theorem radialTuple_nilpotent (T : ContractionTuple d E) {N : ℕ}
    (hT : JointlyNilpotent T N) (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    JointlyNilpotent (radialTuple T r hr) N := by
  intro w hw
  rw [radialWord, hT w hw, smul_zero]

private noncomputable def radialPolynomial (p : Polynomial d) (T : ContractionTuple d E)
    (r : ℝ) : Operator E :=
  p.sum fun m c => c • (List.ofFn fun i => ((r : ℂ) • T.operator i) ^ m i).prod

private theorem continuous_radialPolynomial (p : Polynomial d) (T : ContractionTuple d E) :
    Continuous (radialPolynomial p T) := by
  classical
  unfold radialPolynomial
  simp only [MvPolynomial.sum_def]
  apply continuous_finset_sum
  intro m _
  apply continuous_const.smul
  simp only [List.ofFn_eq_map]
  have h (w : List (Fin d)) :
      Continuous (fun r : ℝ => (w.map fun i => ((r : ℂ) • T.operator i) ^ m i).prod) := by
    induction w with
    | nil => exact continuous_const
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((Complex.continuous_ofReal.smul continuous_const).pow _).mul ih
  exact h _

private theorem norm_summable_nilpotent (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (T : ContractionTuple d E)
    {N : ℕ} (hT : JointlyNilpotent T N) : Summable fun k => ‖evaluate (p k) T‖ :=
  summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk => by
    have hk' : N < k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [evaluate_homogeneous_eq_zero_of_nilpotent T hT hk' (p k) (hp k), norm_zero]

/-- Supremum over strict tuples for which the homogeneous evaluations are norm summable. -/
noncomputable def strictSummableSeriesSchurAglerNorm (p : ℕ → Polynomial d) : ℝ≥0∞ :=
  sSup {r | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : CompleteSpace E) (T : ContractionTuple d E),
        (∀ i, ‖T.operator i‖ < 1) ∧
        (Summable fun k => ‖evaluate (p k) T‖) ∧ r = ENNReal.ofReal ‖∑' k, evaluate (p k) T‖}

theorem nilpotent_cutoff_le_strictSummableSeriesSchurAglerNorm [CompleteSpace E]
    (p : ℕ → Polynomial d) (hp : ∀ k, (p k).IsHomogeneous k)
    (T : ContractionTuple d E) {N : ℕ} (hT : JointlyNilpotent T N) :
    ENNReal.ofReal ‖evaluate (homogeneousCutoff (N + 1) p) T‖ ≤
      strictSummableSeriesSchurAglerNorm p := by
  let pN := homogeneousCutoff (N + 1) p
  let f (r : ℝ) := ENNReal.ofReal ‖radialPolynomial pN T r‖
  have hf : Continuous f :=
    ENNReal.continuous_ofReal.comp (continuous_radialPolynomial pN T).norm
  have hb : Set.Ico (0 : ℝ) 1 ⊆ {r | f r ≤ strictSummableSeriesSchurAglerNorm p} := by
    intro r hr
    let Tr := radialTuple T r hr
    have hTr := radialTuple_nilpotent T hT r hr
    change ENNReal.ofReal ‖evaluate pN Tr‖ ≤ strictSummableSeriesSchurAglerNorm p
    rw [evaluate_homogeneousCutoff_eq_tsum_of_nilpotent p hp Tr hTr (Nat.lt_succ_self N)]
    exact le_sSup ⟨E, inferInstance, inferInstance, inferInstance, Tr,
      radialTuple_strict T r hr, norm_summable_nilpotent p hp Tr hTr, rfl⟩
  have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hm := closure_minimal hb (isClosed_le hf continuous_const) h1
  change ENNReal.ofReal ‖radialPolynomial pN T 1‖ ≤ _ at hm
  simpa only [radialPolynomial, Complex.ofReal_one, one_smul, evaluate] using hm

/-- The finite coefficient tests recover the supremum over strict summable tuples. -/
theorem strictSummableSeriesSchurAglerNorm_eq_iSup (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) :
    strictSummableSeriesSchurAglerNorm p =
      ⨆ N, finiteCoefficientTest N (homogeneousCutoff (N + 1) p) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨E, g, h, hc, T, _, hT, rfl⟩
    letI := g
    letI := h
    letI := hc
    exact tsum_evaluate_le_iSup_finiteCoefficientTest p hp T hT
  · apply iSup_le
    intro N
    apply iSup_le
    intro G
    let T := gramTuple G.property
    let pN := homogeneousCutoff (N + 1) p
    have hT : JointlyNilpotent T N := hilbertWord_eq_zero G.property
    change ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector N pN))) ≤ _
    rw [← evaluate_gramUnit_norm_sq G.property pN, Real.sqrt_sq (norm_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal
      ((evaluate pN T).unit_le_opNorm (gramUnit G.property) (gramUnit_norm G.property).le)).trans
        (nilpotent_cutoff_le_strictSummableSeriesSchurAglerNorm p hp T hT)

theorem strictSummableSeriesSchurAglerNorm_eq_summableSeriesSchurAglerNorm
    (p : ℕ → Polynomial d) (hp : ∀ k, (p k).IsHomogeneous k) :
    strictSummableSeriesSchurAglerNorm p = summableSeriesSchurAglerNorm p := by
  rw [strictSummableSeriesSchurAglerNorm_eq_iSup p hp, summableSeriesSchurAglerNorm_eq_iSup p hp]

end Tridisk.FiniteMoments
