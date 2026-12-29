import Tridisk.FiniteMoments.FejerApproximation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-!
# Fejér summation of homogeneous operator series

Absolute summability of the evaluated homogeneous terms suffices for convergence
in operator norm of the Fejér sums. The graded corner of a finite homogeneous
cutoff is the corner of its Fejér sum in the original space.
-/

namespace Tridisk.FiniteMoments

open Filter
open scoped Topology InnerProductSpace ENNReal

/-- The fraction of n grades that admit a shift of length k. -/
noncomputable def fejerWeight (n k : ℕ) : ℂ := ((n - k : ℕ) : ℂ) / n

theorem fejerWeight_norm_le_one (n k : ℕ) : ‖fejerWeight n k‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [fejerWeight, hn]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [fejerWeight, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hn']
    exact_mod_cast Nat.sub_le n k

@[simp] theorem fejerWeight_eq_zero (n k : ℕ) (h : n ≤ k) : fejerWeight n k = 0 := by
  simp [fejerWeight, Nat.sub_eq_zero_of_le h]

theorem fejerWeight_tendsto_one (k : ℕ) :
    Tendsto (fun n => fejerWeight n k) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat k)
  have hl : Tendsto (fun n : ℕ => (↑(n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hk : k ≤ n := (le_max_left ..).trans hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by
        have hn1 : 1 ≤ n := (le_max_right ..).trans hn
        omega
      exact_mod_cast this
    rw [Nat.cast_sub hk, sub_div, div_self hn0]
  simpa only [fejerWeight, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
    using hl.ofReal

/-- The Fejér sum of a sequence, which has only finitely many nonzero weights. -/
noncomputable def fejerSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (n : ℕ) (a : ℕ → F) : F :=
  ∑ k ∈ Finset.range n, fejerWeight n k • a k

theorem fejerSum_eq_tsum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (n : ℕ) (a : ℕ → F) :
    fejerSum n a = ∑' k, fejerWeight n k • a k := by
  symm
  apply tsum_eq_sum
  intro k hk
  rw [fejerWeight_eq_zero n k (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))), zero_smul]

theorem tendsto_fejerSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (a : ℕ → F) (ha : Summable fun k => ‖a k‖) :
    Tendsto (fun n => fejerSum n a) atTop (𝓝 (∑' k, a k)) := by
  simp only [fejerSum_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence ha
  · intro k
    simpa only [one_smul] using (fejerWeight_tendsto_one k).smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a k) atTop (𝓝 (a k)))
  · refine Eventually.of_forall fun n k => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (fejerWeight_norm_le_one n k)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem monomial_degree_eq_total (m : Fin d →₀ ℕ) :
    degree (m : Exponent d) = m.degree := by
  rw [degree, Finsupp.degree]
  exact (Finsupp.sum_fintype m (fun _ v => v) (fun _ => rfl)).symm

private theorem degree_eq_of_mem_support {p : Polynomial d} {k : ℕ}
    (hp : p.IsHomogeneous k) {m : Fin d →₀ ℕ} (hm : m ∈ p.support) : degree m = k := by
  rw [monomial_degree_eq_total]
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero h)

theorem fejerCorner_homogeneous (n : ℕ) (p : Polynomial d) {k : ℕ} (hp : p.IsHomogeneous k)
    (T : ContractionTuple d E) (x y : E) :
    fejerCorner n p T x y = fejerWeight n k * ⟪y, evaluate p T x⟫_ℂ := by
  simp only [fejerCorner_formula, evaluate, MvPolynomial.sum_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right, Finset.mul_sum, fejerWeight]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [degree_eq_of_mem_support hp hm]

/-- The polynomial assembled from its homogeneous pieces of degree below n. -/
noncomputable def homogeneousCutoff (n : ℕ) (p : ℕ → Polynomial d) : Polynomial d :=
  ∑ k ∈ Finset.range n, p k

private theorem fejerCorner_sum (n : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Polynomial d)
    (T : ContractionTuple d E) (x y : E) :
    fejerCorner n (∑ k ∈ s, p k) T x y = ∑ k ∈ s, fejerCorner n (p k) T x y := by
  simp only [fejerCorner, ← evaluationHom_eq_evaluate, map_sum, ContinuousLinearMap.sum_apply,
    inner_sum, Finset.mul_sum]

theorem fejerCorner_homogeneousCutoff (n : ℕ) (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (T : ContractionTuple d E) (x y : E) :
    fejerCorner n (homogeneousCutoff n p) T x y =
      ⟪y, fejerSum n (fun k => evaluate (p k) T) x⟫_ℂ := by
  unfold homogeneousCutoff fejerSum
  rw [fejerCorner_sum]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum,
    inner_smul_right]
  exact Finset.sum_congr rfl fun k _ => fejerCorner_homogeneous n (p k) (hp k) T x y

theorem tendsto_fejerCorner_homogeneousCutoff [CompleteSpace E] (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (T : ContractionTuple d E)
    (hT : Summable fun k => ‖evaluate (p k) T‖) (x y : E) :
    Tendsto (fun n => fejerCorner n (homogeneousCutoff n p) T x y)
      atTop (𝓝 ⟪y, (∑' k, evaluate (p k) T) x⟫_ℂ) := by
  simp only [fejerCorner_homogeneousCutoff _ _ hp]
  let L : Operator E →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ E x)
  exact (L.continuous.tendsto _).comp (tendsto_fejerSum (fun k => evaluate (p k) T) hT)

theorem homogeneousCutoff_coefficient (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) {n : ℕ} (m : Fin d →₀ ℕ) (hm : m.degree < n) :
    MvPolynomial.coeff m (homogeneousCutoff n p) = MvPolynomial.coeff m (p m.degree) := by
  rw [homogeneousCutoff, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_single_of_mem m.degree (Finset.mem_range.mpr hm) fun k _ hk => ?_
  exact (hp k).coeff_eq_zero hk.symm

/-- Once the cutoff exceeds the degree ball, its retained coefficient vector is fixed. -/
theorem homogeneousCutoff_vector_stable (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) {N n m : ℕ} (hn : N < n) (hm : N < m) :
    polynomialVector N (homogeneousCutoff n p) = polynomialVector N (homogeneousCutoff m p) := by
  funext a
  let b := Finsupp.equivFunOnFinite.symm a.val
  have hb : (b : Exponent d) = a.val := Finsupp.equivFunOnFinite.apply_symm_apply a.val
  have hdeg : b.degree ≤ N := by
    rw [← monomial_degree_eq_total, hb]
    exact a.property
  simp only [polynomialVector_apply]
  change MvPolynomial.coeff b (homogeneousCutoff n p) =
    MvPolynomial.coeff b (homogeneousCutoff m p)
  rw [homogeneousCutoff_coefficient p hp b (hdeg.trans_lt hn),
    homogeneousCutoff_coefficient p hp b (hdeg.trans_lt hm)]

theorem evaluate_homogeneous_eq_zero_of_nilpotent (T : ContractionTuple d E) {N k : ℕ}
    (hT : JointlyNilpotent T N) (hk : N < k) (p : Polynomial d) (hp : p.IsHomogeneous k) :
    evaluate p T = 0 := by
  classical
  rw [← evaluationHom_eq_evaluate]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hT' := (jointlyNilpotent_iff T).mp hT (m : Exponent d)
    ((degree_eq_of_mem_support hp hm).symm ▸ hk)
  change evaluationHom T (MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite m)) 1) = 0 at hT'
  rw [Finsupp.equivFunOnFinite.symm_apply_apply] at hT'
  have hc : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.C (MvPolynomial.coeff m p) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hc, map_mul, hT', mul_zero]

theorem evaluate_homogeneousCutoff_eq_tsum_of_nilpotent (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (T : ContractionTuple d E) {N n : ℕ}
    (hT : JointlyNilpotent T N) (hn : N < n) :
    evaluate (homogeneousCutoff n p) T = ∑' k, evaluate (p k) T := by
  simp only [homogeneousCutoff, ← evaluationHom_eq_evaluate, map_sum]
  symm
  apply tsum_eq_sum
  intro k hk
  rw [evaluationHom_eq_evaluate]
  exact evaluate_homogeneous_eq_zero_of_nilpotent T hT
    (hn.trans_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))) (p k) (hp k)

/-- Finite coefficient tests dominate the operator series whenever its homogeneous
operator evaluations are norm summable at the tuple in question. -/
theorem tsum_evaluate_le_iSup_finiteCoefficientTest [CompleteSpace E]
    (p : ℕ → Polynomial d) (hp : ∀ k, (p k).IsHomogeneous k) (T : ContractionTuple d E)
    (hT : Summable fun k => ‖evaluate (p k) T‖) :
    ENNReal.ofReal ‖∑' k, evaluate (p k) T‖ ≤
      ⨆ N, finiteCoefficientTest N (homogeneousCutoff (N + 1) p) := by
  let B := ⨆ N, finiteCoefficientTest N (homogeneousCutoff (N + 1) p)
  change ENNReal.ofReal ‖∑' k, evaluate (p k) T‖ ≤ B
  by_cases hB : B = ⊤
  · rw [hB]
    exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hB]
    apply norm_le_of_unit_corners _ ENNReal.toReal_nonneg
    intro x y hx hy
    have hLim := (tendsto_fejerCorner_homogeneousCutoff p hp T hT x y).comp
      (tendsto_add_atTop_nat 1)
    apply le_of_tendsto hLim.norm
    refine Eventually.of_forall fun N => ?_
    let pN := homogeneousCutoff (N + 1) p
    have hF : ENNReal.ofReal ‖evaluate pN (gradeTuple (N + 1) T)‖ ≤ B :=
      (nilpotent_norm_le_finiteCoefficientTest N pN _ (gradeTuple_jointlyNilpotent T)).trans
        (le_iSup (fun N => finiteCoefficientTest N (homogeneousCutoff (N + 1) p)) N)
    exact (fejerCorner_norm_le (Nat.zero_lt_succ N) pN T hx hy).trans
      ((ENNReal.ofReal_le_iff_le_toReal hB).mp hF)

/-- The series supremum over tuples where the homogeneous evaluations are norm summable. -/
noncomputable def summableSeriesSchurAglerNorm (p : ℕ → Polynomial d) : ℝ≥0∞ :=
  sSup {r | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : CompleteSpace E) (T : ContractionTuple d E),
        (Summable fun k => ‖evaluate (p k) T‖) ∧ r = ENNReal.ofReal ‖∑' k, evaluate (p k) T‖}

theorem summableSeriesSchurAglerNorm_eq_iSup (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) :
    summableSeriesSchurAglerNorm p =
      ⨆ N, finiteCoefficientTest N (homogeneousCutoff (N + 1) p) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨E, g, h, hC, T, hT, rfl⟩
    letI := g
    letI := h
    letI := hC
    exact tsum_evaluate_le_iSup_finiteCoefficientTest p hp T hT
  · apply iSup_le
    intro N
    apply iSup_le
    intro G
    let T := gramTuple G.property
    let pN := homogeneousCutoff (N + 1) p
    have hN : JointlyNilpotent T N := hilbertWord_eq_zero G.property
    have hS : Summable fun k => ‖evaluate (p k) T‖ :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk => by
        have hk' : N < k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
        rw [evaluate_homogeneous_eq_zero_of_nilpotent T hN hk' (p k) (hp k), norm_zero]
    change ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector N pN))) ≤ _
    rw [← evaluate_gramUnit_norm_sq G.property pN, Real.sqrt_sq (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal ((evaluate pN T).unit_le_opNorm (gramUnit G.property) (gramUnit_norm G.property).le)).trans ?_
    rw [evaluate_homogeneousCutoff_eq_tsum_of_nilpotent p hp T hN (Nat.lt_succ_self N)]
    apply le_sSup
    exact ⟨GramHilbert G.property.posSemidef, inferInstance, inferInstance,
      inferInstance, T, hS, rfl⟩

end Tridisk.FiniteMoments
