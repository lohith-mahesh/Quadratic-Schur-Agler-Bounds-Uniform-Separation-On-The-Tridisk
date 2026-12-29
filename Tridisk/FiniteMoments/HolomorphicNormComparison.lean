import Tridisk.FiniteMoments.HolomorphicCoefficientTests
import Tridisk.Foundations.CoordinateChanges

/-! Polynomial scalar-to-operator comparisons pass to holomorphic functions
by uniform scalar approximation of radial dilates and absolute operator
convergence on strict tuples. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal
open Filter
open scoped Topology

variable {d : ℕ}

private theorem geometric_tail_error (a : ℕ → ℂ) (v : ℂ) {C q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hb : ∀ n, ‖a n‖ ≤ C * q ^ n)
    (hv : HasSum a v) (N : ℕ) :
    ‖(∑ n ∈ Finset.range N, a n) - v‖ ≤ C * q ^ N / (1 - q) := by
  have hg : Summable fun n : ℕ => q ^ n := summable_geometric_of_lt_one hq hq1
  have hn : Summable fun n => ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hg.mul_left C)
  rw [← hv.tsum_eq, ← hn.of_norm.sum_add_tsum_nat_add N, sub_add_cancel_left, norm_neg]
  have hn_tail : Summable (fun n : ℕ => ‖a (n + N)‖) := (summable_nat_add_iff N).mpr hn
  have hb_tail (n : ℕ) : ‖a (n + N)‖ ≤ (C * q ^ N) * q ^ n := by
    have h := hb (n + N)
    rwa [pow_add, show C * (q ^ n * q ^ N) = C * q ^ N * q ^ n by ring] at h
  exact (norm_tsum_le_tsum_norm hn_tail).trans
    ((hn_tail.tsum_mono (hg.mul_left (C * q ^ N)) hb_tail).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]))

set_option maxHeartbeats 800000 in
/-- Scalar Taylor truncations of a fixed radial dilate converge uniformly
on the closed unit polydisk, with a geometric error bound. -/
theorem radialTaylor_uniformError (f : HolomorphicPolydisk d) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ) (z : ClosedPolydisk d),
      ‖MvPolynomial.eval ((r : ℂ) • z.val) (homogeneousCutoff N (taylorBlocks f)) -
          f ((r : ℂ) • z.val)‖ ≤ C * q ^ N / (1 - q) := by
  let s := (r + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  obtain ⟨C, hC, hCbound⟩ := taylorBlocks_cauchy_bound f s hs hs1
  let q := r / s
  have hq : 0 < q := div_pos hr hs
  have hq1 : q < 1 := (div_lt_one hs).mpr hrs
  refine ⟨C, q, hC, hq, hq1, fun N z => ?_⟩
  let w : Coordinates d := (r : ℂ) • z.val
  have hw : w ∈ OpenPolydisk d := by
    intro i
    change ‖(r : ℂ) * z.val i‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (z.property i)).trans_lt hr1
  let a (n : ℕ) := MvPolynomial.eval w (taylorBlocks f n)
  have hb (n : ℕ) : ‖a n‖ ≤ C * q ^ n := by
    change ‖MvPolynomial.eval ((r : ℂ) • z.val) (taylorBlocks f n)‖ ≤ _
    simp only [taylorBlocks, eval_powerSeriesBlocks, ContinuousMultilinearMap.map_smul_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ r ^ n * (C / s ^ n) := mul_le_mul_of_nonneg_left
        (by simpa [taylorBlocks] using hCbound n z) (pow_nonneg hr.le _)
      _ = _ := by
        change r ^ n * (C / s ^ n) = C * (r / s) ^ n
        calc
          _ = C * (r ^ n / s ^ n) := by simp only [div_eq_mul_inv]; ac_rfl
          _ = _ := congrArg (C * ·) (div_pow r s n).symm
  change ‖MvPolynomial.eval w (homogeneousCutoff N (taylorBlocks f)) - f w‖ ≤ _
  simpa only [homogeneousCutoff, map_sum] using
    geometric_tail_error a (f w) hq.le hq1 hb (hasSum_taylorBlocks f hw) N

/-- The manuscript's radial approximation step: in any dimension where the
polynomial von Neumann inequality holds, the holomorphic norms agree. -/
theorem holomorphicNorm_eq_of_polynomialNorm_le (f : HolomorphicPolydisk d)
    (hpoly : ∀ p : Polynomial d, schurAglerNorm p ≤ polydiskNorm p) :
    holomorphicSchurAglerNorm f = holomorphicScalarNorm f := by
  refine le_antisymm ?_ (holomorphicScalarNorm_le_schurAglerNorm f)
  by_cases htop : holomorphicScalarNorm f = ∞
  · simp [htop]
  let M := (holomorphicScalarNorm f).toReal
  have hm : ENNReal.ofReal M = holomorphicScalarNorm f := ENNReal.ofReal_toReal htop
  refine sSup_le ?_
  rintro _ ⟨E, g, h, hc, T, hT, rfl⟩
  letI := g
  letI := h
  letI := hc
  obtain ⟨r, hr, hr1, hTr⟩ := strict_tuple_radius T hT
  let S : ContractionTuple d E := {
    operator i := ((r : ℂ)⁻¹) • T.operator i
    contractive i := by
      refine (norm_smul_le ((r : ℂ)⁻¹) (T.operator i)).trans ?_
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (hTr i) (inv_nonneg.mpr hr.le)).trans
        (inv_mul_cancel₀ hr.ne').le
    commutes i j := by
      change ((r : ℂ)⁻¹ • T.operator i) * ((r : ℂ)⁻¹ • T.operator j) =
        ((r : ℂ)⁻¹ • T.operator j) * ((r : ℂ)⁻¹ • T.operator i)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, (T.commutes i j).eq] }
  have hrn : ‖(r : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr1.le
  have ext_operator (A B : ContractionTuple d E) (h : A.operator = B.operator) : A = B := by
    cases A; cases B; congr
  have hS : S.scaleCoordinates (fun _ => (r : ℂ)) (fun _ => hrn) = T := by
    apply ext_operator
    funext i
    change (r : ℂ) • ((r : ℂ)⁻¹ • T.operator i) = T.operator i
    rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  obtain ⟨C, q, hC, hq, hq1, hbound⟩ := radialTaylor_uniformError f hr hr1
  let ε (N : ℕ) := C * q ^ N / (1 - q)
  let Q (N : ℕ) := coordinateScale (fun _ => (r : ℂ)) (homogeneousCutoff N (taylorBlocks f))
  have hQ (N : ℕ) : polydiskNorm (Q N) ≤ ENNReal.ofReal (M + ε N) := by
    refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
    rw [show MvPolynomial.eval z.val (Q N) =
      MvPolynomial.eval ((r : ℂ) • z.val) (homogeneousCutoff N (taylorBlocks f)) by
        dsimp only [Q]
        exact eval_coordinateScale _ _ _]
    let w : OpenPolydisk d := ⟨(r : ℂ) • z.val, fun i => by
      change ‖(r : ℂ) * z.val i‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (z.property i)).trans_lt hr1⟩
    have hw : ‖f w.val‖ ≤ M := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((le_iSup (fun w : OpenPolydisk d => ENNReal.ofReal ‖f w.val‖) w).trans_eq hm.symm)
    calc
      _ ≤ ‖f w.val‖ + ‖MvPolynomial.eval w.val (homogeneousCutoff N (taylorBlocks f)) - f w.val‖ := by
        have heq : f w.val +
            (MvPolynomial.eval w.val (homogeneousCutoff N (taylorBlocks f)) - f w.val) =
            MvPolynomial.eval w.val (homogeneousCutoff N (taylorBlocks f)) := by abel
        simpa only [heq] using
          norm_add_le (f w.val) (MvPolynomial.eval w.val (homogeneousCutoff N (taylorBlocks f)) - f w.val)
      _ ≤ _ := add_le_add hw (hbound N z)
  have he (N : ℕ) : evaluate (Q N) S = evaluate (homogeneousCutoff N (taylorBlocks f)) T := by
    dsimp only [Q]
    rw [evaluate_coordinateScale S _ (fun _ => hrn), hS]
  have hloop (N : ℕ) :
      ENNReal.ofReal ‖evaluate (homogeneousCutoff N (taylorBlocks f)) T‖ ≤
        ENNReal.ofReal (M + ε N) := by
    rw [← he]
    exact (evaluation_le_schurAglerNorm _ _).trans ((hpoly _).trans (hQ N))
  have hL : Tendsto (fun N => evaluate (homogeneousCutoff N (taylorBlocks f)) T)
      atTop (nhds (evaluateHolomorphic f T)) := by
    simpa only [homogeneousCutoff, ← evaluationHom_eq_evaluate, map_sum] using
      (evaluateHolomorphic_hasSum f T hT).tendsto_sum_nat
  have hR : Tendsto (fun N => M + ε N) atTop (nhds M) := by
    have hzero : Tendsto (fun N : ℕ => q ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
    simpa [ε] using (tendsto_const_nhds (x := M)).add ((hzero.const_mul C).div_const (1 - q))
  change ENNReal.ofReal ‖evaluateHolomorphic f T‖ ≤ holomorphicScalarNorm f
  rw [← hm]
  exact le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL.norm)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR) hloop

end Tridisk.FiniteMoments
