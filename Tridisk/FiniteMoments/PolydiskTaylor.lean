import Tridisk.FiniteMoments.TaylorBlocks
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul

/-! Restriction of the multivariate Taylor expansion to complex lines.
The local coefficients are identified with the one-variable Cauchy
coefficients, so their expansion holds throughout the open polydisk. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal NNReal
open Complex

variable {d : ℕ}

/-- Complex analytic functions on the open unit polydisk. The values of a
representative outside the polydisk do not participate in any test. -/
structure HolomorphicPolydisk (d : ℕ) where
  toFun : Coordinates d → ℂ
  analytic : AnalyticOnNhd ℂ toFun (OpenPolydisk d)

instance : CoeFun (HolomorphicPolydisk d) (fun _ => Coordinates d → ℂ) where
  coe := HolomorphicPolydisk.toFun

noncomputable def localTaylorSeries (f : HolomorphicPolydisk d) :
    FormalMultilinearSeries ℂ (Coordinates d) ℂ :=
  (f.analytic 0 (zero_mem_openPolydisk d)).choose

theorem has_localTaylorSeries (f : HolomorphicPolydisk d) :
    HasFPowerSeriesAt f (localTaylorSeries f) 0 :=
  (f.analytic 0 (zero_mem_openPolydisk d)).choose_spec

noncomputable def taylorBlocks (f : HolomorphicPolydisk d) : ℕ → Polynomial d :=
  powerSeriesBlocks (localTaylorSeries f)

theorem taylorBlocks_homogeneous (f : HolomorphicPolydisk d) (n : ℕ) :
    (taylorBlocks f n).IsHomogeneous n := powerSeriesBlocks_homogeneous (localTaylorSeries f) n

/-- The Taylor blocks depend only on the function on the open polydisk. -/
theorem taylorBlocks_congr {f g : HolomorphicPolydisk d}
    (h : Set.EqOn f g (OpenPolydisk d)) : taylorBlocks f = taylorBlocks g := by
  apply powerSeriesBlocks_eq_of_hasFPowerSeriesAt (has_localTaylorSeries f) (has_localTaylorSeries g)
  exact Filter.Eventually.mono ((isOpen_openPolydisk d).mem_nhds (zero_mem_openPolydisk d))
    (fun z hz => h hz)

private noncomputable def line (z : Coordinates d) : ℂ →L[ℂ] Coordinates d :=
  ContinuousLinearMap.toSpanSingleton ℂ z

private theorem line_apply (z : Coordinates d) (w : ℂ) : line z w = w • z := rfl

private theorem line_comp_const_one {ι : Type} (z : Coordinates d) :
    (line z : ℂ → Coordinates d) ∘ (fun _ : ι => (1 : ℂ)) = fun _ => z := by
  funext i
  change line z 1 = z
  rw [line_apply, one_smul]

private theorem line_hasFPowerSeries {f : Coordinates d → ℂ}
    {p : FormalMultilinearSeries ℂ (Coordinates d) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (z : Coordinates d) (hz : ‖z‖ ≤ 1) :
    HasFPowerSeriesAt (fun w : ℂ => f (w • z)) (p.compContinuousLinearMap (line z)) 0 := by
  obtain ⟨r, hr⟩ := hp
  have hline : ‖line z‖ ≤ 1 := (ContinuousLinearMap.norm_toSpanSingleton ℂ z).trans_le hz
  have hn (n : ℕ) : ‖(p.compContinuousLinearMap (line z)) n‖ ≤ ‖p n‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact by simp [Finset.prod_const, pow_le_one₀ (norm_nonneg _) hline]
  refine ⟨r, hr.r_le.trans (FormalMultilinearSeries.radius_le_of_le hn), hr.r_pos, ?_⟩
  intro w hw
  have hlw : ‖line z w‖ ≤ ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hline (norm_nonneg w))
  have hw' : line z w ∈ EMetric.ball (0 : Coordinates d) r := by
    rw [mem_emetric_ball_zero_iff] at hw ⊢
    exact (enorm_le_iff_norm_le.mpr hlw).trans_lt hw
  simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_apply,
    line_apply, zero_add] using hr.hasSum hw'

private theorem line_mapsTo (z : Coordinates d) (R : ℝ≥0)
    (hz : ∀ i, (R : ℝ) * ‖z i‖ < 1) :
    Set.MapsTo (line z) (Metric.closedBall (0 : ℂ) R) (OpenPolydisk d) := by
  intro w hw i
  have hw' := mem_closedBall_zero_iff.mp hw
  change ‖w * z i‖ < 1
  exact (norm_mul _ _).le.trans_lt ((mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans_lt (hz i))

private theorem line_differentiableOn (f : HolomorphicPolydisk d) (z : Coordinates d)
    (R : ℝ≥0) (hz : ∀ i, (R : ℝ) * ‖z i‖ < 1) :
    DifferentiableOn ℂ (fun w : ℂ => f (w • z)) (Metric.closedBall 0 R) :=
  (f.analytic.differentiableOn.comp (line z).differentiable.differentiableOn (line_mapsTo z R hz))

private theorem line_series_eq_cauchy (f : HolomorphicPolydisk d) (z : Coordinates d)
    (h1 : ‖z‖ ≤ 1) (R : ℝ≥0) (hR : 0 < R) (hz : ∀ i, (R : ℝ) * ‖z i‖ < 1) :
    (localTaylorSeries f).compContinuousLinearMap (line z) =
      cauchyPowerSeries (fun w : ℂ => f (w • z)) 0 R :=
  (line_hasFPowerSeries (has_localTaylorSeries f) z h1).eq_formalMultilinearSeries
    ((line_differentiableOn f z R hz).hasFPowerSeriesOnBall hR).hasFPowerSeriesAt

theorem hasSum_taylorBlocks (f : HolomorphicPolydisk d) {z : Coordinates d}
    (hz : z ∈ OpenPolydisk d) :
    HasSum (fun n => MvPolynomial.eval z (taylorBlocks f n)) (f z) := by
  have h1 : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hz
  obtain ⟨R, hR, hnorm⟩ : ∃ R : ℝ≥0, 1 < (R : ℝ) ∧ (R : ℝ) * ‖z‖ < 1 := by
    let u := 1 + (1 - ‖z‖) / 2
    have hn : 1 < u := by dsimp [u]; linarith
    have hb : u * ‖z‖ < 1 := by
      dsimp [u]
      nlinarith [sq_nonneg (1 - ‖z‖)]
    exact ⟨⟨u, by linarith⟩, hn, hb⟩
  have hpR : 0 < R := by exact_mod_cast (show (0 : ℝ) < R by linarith)
  have hcoord (i : Fin d) : (R : ℝ) * ‖z i‖ < 1 :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) R.coe_nonneg).trans_lt hnorm
  have hs := (line_differentiableOn f z R hcoord).hasFPowerSeriesOnBall hpR
  rw [← line_series_eq_cauchy f z h1.le R hpR hcoord] at hs
  have hmem : (1 : ℂ) ∈ EMetric.ball 0 (R : ℝ≥0∞) := by
    rw [mem_emetric_ball_zero_iff, enorm_lt_coe]
    exact_mod_cast (by simpa using hR : ‖(1 : ℂ)‖ < (R : ℝ))
  simpa only [taylorBlocks, eval_powerSeriesBlocks, FormalMultilinearSeries.compContinuousLinearMap_apply,
    line_comp_const_one, line_apply, one_smul, zero_add] using hs.hasSum hmem


/-- The scalar Cauchy bound with a specified bound on the radius-`s` polydisk. -/
theorem taylorBlocks_cauchy_bound_of_bound (f : HolomorphicPolydisk d) {s C : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hbound : ∀ z : Coordinates d, (∀ i, ‖z i‖ ≤ s) → ‖f z‖ ≤ C)
    (n : ℕ) (z : ClosedPolydisk d) :
    ‖MvPolynomial.eval z.val (taylorBlocks f n)‖ ≤ C / s ^ n := by
  let D : Set (Coordinates d) := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) s)
  have hmem (z : Coordinates d) : z ∈ D ↔ ∀ i, ‖z i‖ ≤ s := by
    simp [D, Set.mem_pi, mem_closedBall_zero_iff]
  let R : ℝ≥0 := ⟨s, hs.le⟩
  have hR : 0 < R := hs
  have hz : ‖z.val‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr z.property
  have hcR (i : Fin d) : (R : ℝ) * ‖z.val i‖ < 1 :=
    (mul_le_of_le_one_right hs.le (z.property i)).trans_lt hs1
  have hexp := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1))
    (line_series_eq_cauchy f z.val hz R hR hcR)
  have he : MvPolynomial.eval z.val (taylorBlocks f n) =
      cauchyPowerSeries (fun w : ℂ => f (w • z.val)) 0 s n (fun _ => 1) := by
    simpa only [taylorBlocks, eval_powerSeriesBlocks, FormalMultilinearSeries.compContinuousLinearMap_apply,
      line_comp_const_one, R, NNReal.coe_mk] using hexp
  rw [he, cauchyPowerSeries_apply]
  have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := (0 : ℂ)) (R := s) (C := s⁻¹ ^ n * s⁻¹ * C) hs.le
    (f := fun w => (1 / (w - 0)) ^ n • (w - 0)⁻¹ • f (w • z.val)) (by
      intro w hw
      have hws : ‖w‖ = s := mem_sphere_zero_iff_norm.mp hw
      have hwD : w • z.val ∈ D := (hmem _).mpr fun i => by
        change ‖w * z.val i‖ ≤ s
        rw [norm_mul, hws]
        exact mul_le_of_le_one_right hs.le (z.property i)
      simp only [sub_zero, norm_smul, norm_pow, norm_inv, one_div, hws]
      calc
        s⁻¹ ^ n * (s⁻¹ * ‖f (w • z.val)‖) ≤ s⁻¹ ^ n * (s⁻¹ * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound _ ((hmem _).mp hwD))
            (inv_nonneg.mpr hs.le)) (pow_nonneg (inv_nonneg.mpr hs.le) _)
        _ = s⁻¹ ^ n * s⁻¹ * C := by ring)
  refine hb.trans_eq ?_
  rw [div_eq_mul_inv, inv_pow]
  field_simp [hs.ne']
  ring

/-- A uniform scalar Cauchy bound on each block, obtained by restricting to
every line through a point of the closed unit polydisk. The constant is
finite even for an unbounded holomorphic function on the open polydisk. -/
theorem taylorBlocks_cauchy_bound (f : HolomorphicPolydisk d) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ClosedPolydisk d),
      ‖MvPolynomial.eval z.val (taylorBlocks f n)‖ ≤ C / s ^ n := by
  let D : Set (Coordinates d) := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) s)
  have hc : IsCompact D := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem (z : Coordinates d) : z ∈ D ↔ ∀ i, ‖z i‖ ≤ s := by
    simp [D, Set.mem_pi, mem_closedBall_zero_iff]
  have hsD : D ⊆ OpenPolydisk d := fun z hz i => ((hmem z).mp hz i).trans_lt hs1
  have hd0 : (0 : Coordinates d) ∈ D := (hmem _).mpr (by simp [hs.le])
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨0, hd0⟩ (f.analytic.continuousOn.mono hsD).norm
  let C := ‖f y‖
  exact ⟨C, norm_nonneg _, taylorBlocks_cauchy_bound_of_bound f hs hs1
    (fun z hz => hmax ((hmem z).mpr hz))⟩

end Tridisk.FiniteMoments
