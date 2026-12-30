import Tridisk.UniformQuotient.PolynomialApproximation

/-! # Unit-ball polynomial approximation at strict evaluation tuples -/

open Filter Set Metric
open scoped ENNReal Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

/-- Bounded analytic functions in the scalar unit ball are approximable on every
smaller closed polydisk by polynomials in the same scalar unit ball. -/
theorem exists_unit_polynomial_approx (f : BoundedHolomorphic d) (hf : ‖f‖ ≤ 1)
    {s ε : ℝ} (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε) :
    ∃ p : Polynomial d, polydiskNorm p ≤ 1 ∧ ∀ z : OpenPolydisk d,
      (∀ i, ‖z.val i‖ ≤ s) → ‖MvPolynomial.eval z.val p - f.val z‖ ≤ ε := by
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  let D : Set (Coordinates d) := closedBall 0 s
  have hD : D ⊆ OpenPolydisk d := fun z hz i ↦
    (norm_le_pi_norm z i).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt hs')
  have hum := (isCompact_closedBall (0 : Coordinates d) s).uniformContinuousOn_of_continuous
    (f.representative.analytic.continuousOn.mono hD)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hum e he
  let r := 1 - min (1 / 2) (δ / 2)
  have hr : 0 < r := by dsimp [r]; linarith [min_le_left (1 / 2) (δ / 2)]
  have hr' : r < 1 := by
    dsimp [r]
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)]
  have hrδ : 1 - r < δ := by
    dsimp [r]
    linarith [min_le_right (1 / 2) (δ / 2)]
  have hclose (z : Coordinates d) (hz : z ∈ D) :
      ‖f.representative ((r : ℂ) • z) - f.representative z‖ ≤ e := by
    have hnorm := mem_closedBall_zero_iff.mp hz
    have hn : ‖(r : ℂ) • z‖ ≤ s := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr'.le).trans hnorm
    have hd : dist ((r : ℂ) • z) z < δ := by
      rw [dist_eq_norm, show (r : ℂ) • z - z = ((r : ℂ) - 1) • z by rw [sub_smul, one_smul],
        ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hr'), neg_sub]
      exact ((mul_le_of_le_one_right (sub_nonneg.mpr hr'.le) (hnorm.trans hs'.le))).trans_lt hrδ
    have hh := huc ((r : ℂ) • z) (mem_closedBall_zero_iff.mpr hn) z hz hd
    exact (by simpa only [dist_eq_norm] using hh.le)
  obtain ⟨C, q, hC, hq, hq', hcoeff⟩ := radialTaylor_uniformError f.representative hr hr'
  have hlim : Tendsto (fun n : ℕ ↦ C * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C).div_const (1 - q)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  let P := coordinateScale (fun _ ↦ (r : ℂ)) (homogeneousCutoff N (taylorBlocks f.representative))
  have hP (z : ClosedPolydisk d) :
      ‖MvPolynomial.eval z.val P - f.representative ((r : ℂ) • z.val)‖ ≤ e := by
    rw [show MvPolynomial.eval z.val P =
      MvPolynomial.eval ((r : ℂ) • z.val) (homogeneousCutoff N (taylorBlocks f.representative)) from
        eval_coordinateScale _ _ _]
    exact (hcoeff N z).trans hN.le
  have hPb (z : ClosedPolydisk d) : ‖MvPolynomial.eval z.val P‖ ≤ 1 + e := by
    let w : OpenPolydisk d := ⟨(r : ℂ) • z.val, fun i ↦ by
      change ‖(r : ℂ) * z.val i‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (z.property i)).trans_lt hr'⟩
    have hb : ‖f.representative w‖ ≤ 1 := by
      rw [f.representative_eq w]
      exact (f.val.norm_coe_le_norm w).trans hf
    have heq : f.representative w + (MvPolynomial.eval z.val P - f.representative w) =
        MvPolynomial.eval z.val P := by abel
    have htri := norm_add_le (f.representative w) (MvPolynomial.eval z.val P - f.representative w)
    rw [heq] at htri
    exact htri.trans (add_le_add hb (hP z))
  let a : ℝ := (1 + e)⁻¹
  let p : Polynomial d := MvPolynomial.C (a : ℂ) * P
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have ha' : a ≤ 1 := (inv_le_one₀ (by linarith : 0 < 1 + e)).mpr (by linarith)
  have hab : a * (1 + e) = 1 := inv_mul_cancel₀ (by positivity)
  have hdp (z : ClosedPolydisk d) : ‖MvPolynomial.eval z.val p - MvPolynomial.eval z.val P‖ ≤ e := by
    simp only [p, map_mul, MvPolynomial.eval_C]
    rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha'), neg_sub]
    calc
      _ ≤ (1 - a) * (1 + e) := mul_le_mul_of_nonneg_left (hPb z) (sub_nonneg.mpr ha')
      _ = (1 + e) - a * (1 + e) := by ring
      _ = e := by rw [hab]; ring
  refine ⟨p, iSup_le (fun z ↦ ?_), fun z hz ↦ ?_⟩
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp only [p, map_mul, MvPolynomial.eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hPb z) ha.le).trans_eq hab
  · let w : ClosedPolydisk d := ⟨z.val, fun i ↦ (z.property i).le⟩
    have hzD : z.val ∈ D := mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hs.le).mpr hz)
    rw [← f.representative_eq z]
    have h₁ := hdp w
    have h₂ := hP w
    have h₃ := hclose z.val hzD
    calc
      _ ≤ ‖MvPolynomial.eval z.val p - MvPolynomial.eval z.val P‖ +
          (‖MvPolynomial.eval z.val P - f.representative ((r : ℂ) • z.val)‖ +
           ‖f.representative ((r : ℂ) • z.val) - f.representative z‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ ≤ e + (e + e) := add_le_add h₁ (add_le_add h₂ h₃)
      _ = ε := by dsimp [e]; ring

section StrictEvaluation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The norm of the strict evaluation map can be approximated from below by evaluations
of polynomials in the scalar unit ball. -/
theorem exists_unit_polynomial_eval_above (T : ContractionTuple d H)
    (hT : ∀ j, ‖T.operator j‖ < 1) {C : ℝ} (hC : 0 ≤ C) (h : C < ‖strictEvaluation T hT‖) :
    ∃ p : Polynomial d, polydiskNorm p ≤ 1 ∧ C < ‖strictEvaluation T hT (boundedPolynomial p)‖ := by
  let A := strictEvaluation T hT
  have hf : ∃ f : BoundedHolomorphic d, ‖f‖ ≤ 1 ∧ C < ‖A f‖ := by
    by_contra! hb
    have hA : ‖A.restrictScalars ℝ‖ ≤ C :=
      ContinuousLinearMap.opNorm_le_of_unit_norm hC (fun f hf ↦ hb f hf.le)
    rw [ContinuousLinearMap.norm_restrictScalars] at hA
    exact (not_lt.mpr hA) h
  obtain ⟨f, hf, hAf⟩ := hf
  obtain ⟨s, K, hs, hs', hK, hlocal⟩ := exists_strictEvaluation_diff_bound T hT
  let ε := (‖A f‖ - C) / (K + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hAf) (by linarith)
  have he' : K * ε < ‖A f‖ - C := by
    have hnum := (div_lt_iff₀ (by linarith : 0 < K + 1)).mpr
      (show K * (‖A f‖ - C) < (‖A f‖ - C) * (K + 1) by nlinarith)
    simpa only [ε, mul_div_assoc] using hnum
  obtain ⟨p, hp, hpf⟩ := exists_unit_polynomial_approx f hf hs hs' he
  have hdiff : ‖A (boundedPolynomial p) - A f‖ ≤ K * ε := hlocal _ _ he.le
    (fun z hz ↦ by simpa only [boundedPolynomial_apply] using hpf z hz)
  have hnorm : ‖A f‖ ≤ ‖A (boundedPolynomial p)‖ + ‖A (boundedPolynomial p) - A f‖ := by
    have heq : A (boundedPolynomial p) - (A (boundedPolynomial p) - A f) = A f := by abel
    simpa only [heq] using norm_sub_le (A (boundedPolynomial p)) (A (boundedPolynomial p) - A f)
  exact ⟨p, hp, by linarith⟩

end StrictEvaluation

end
end Tridisk.UniformQuotient

