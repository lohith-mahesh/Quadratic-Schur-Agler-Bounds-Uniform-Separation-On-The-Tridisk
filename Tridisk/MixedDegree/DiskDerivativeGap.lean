import Tridisk.MixedDegree.DiskBoundaryAverage

/-! A boundary-orthogonality estimate for a near-extremal disk map. -/

namespace Tridisk

open Complex Metric Set
open scoped ComplexConjugate

theorem unitCircle_conj_eq_inv {z : ℂ} (hz : z ∈ UnitCircle) : conj z = z⁻¹ := by
  have h := (mem_unitCircle_iff _).1 hz
  simp [Complex.inv_def, ← Complex.sq_norm, h]

private theorem unitCircle_ne_zero {z : ℂ} (hz : z ∈ UnitCircle) : z ≠ 0 := by
  have h := (mem_unitCircle_iff _).1 hz
  intro h'
  simp [h'] at h

private theorem unitCircle_subset_unitDisk : UnitCircle ⊆ UnitDisk :=
  fun _ h => (mem_unitDisk_iff _).2 ((mem_unitCircle_iff _).1 h).le

private theorem dslope_on_unitCircle (F : ℂ → ℂ) {z : ℂ} (hz : z ∈ UnitCircle) :
    dslope F 0 z = conj z * (F z - F 0) := by
  rw [dslope_of_ne _ (unitCircle_ne_zero hz), slope_def_module, sub_zero, smul_eq_mul,
    unitCircle_conj_eq_inv hz]

/-- If the boundary residual is the conjugate of an analytic function that
vanishes at zero, the indicated deficit bound follows from positivity. -/
theorem derivativeGap_of_boundaryOrthogonality {F P G : ℂ → ℂ} {s : ℝ}
    (hF : DifferentiableOn ℂ F UnitDisk)
    (hP : DifferentiableOn ℂ P UnitDisk)
    (hG : DifferentiableOn ℂ G UnitDisk)
    (hUnitF : ∀ z ∈ UnitCircle, ‖F z‖ ≤ 1)
    (hUnitP : ∀ z ∈ UnitCircle, ‖P z‖ = 1)
    (hG0 : G 0 = 0)
    (horth : ∀ z ∈ UnitCircle, F z * conj (z * P z) = conj (G z))
    (hderiv : deriv F 0 = 1 - (s : ℂ))
    (hs : 0 ≤ s) :
    (1+s) * ‖P 0‖ ≤ ‖deriv P 0‖ * ‖F 0‖ + 2*s := by
  let H : ℂ → ℂ := fun z => 1 - dslope F 0 z - conj (F 0) * z
  let K : ℂ → ℂ := fun z => (1 + H z) * P z - G z + conj (F 0) * (z * P z) - F 0 * dslope P 0 z
  let J : ℂ → ℂ := fun z => conj (F 0) * z * conj (P 0)
  let W : ℂ → ℂ := fun z => (2 * (H z).re : ℝ) • conj (P z)
  let Q : ℂ → ℂ := fun z => 2 * H z
  have hdF := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) zero_lt_one)).2 hF
  have hdP := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) zero_lt_one)).2 hP
  have hdH : DifferentiableOn ℂ H UnitDisk :=
    ((differentiableOn_const 1).sub hdF).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hdK : DifferentiableOn ℂ K UnitDisk :=
    (((((differentiableOn_const 1).add hdH).mul hP).sub hG).add
      ((differentiableOn_const _).mul (differentiableOn_id.mul hP))).sub ((differentiableOn_const _).mul hdP)
  have hdJ : DifferentiableOn ℂ J UnitDisk :=
    ((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _)
  have hdQ : DifferentiableOn ℂ Q UnitDisk := (differentiableOn_const 2).mul hdH
  have cH := hdH.continuousOn.mono unitCircle_subset_unitDisk
  have cP := hP.continuousOn.mono unitCircle_subset_unitDisk
  have cK := hdK.continuousOn.mono unitCircle_subset_unitDisk
  have cJ := hdJ.continuousOn.mono unitCircle_subset_unitDisk
  have cQ := hdQ.continuousOn.mono unitCircle_subset_unitDisk
  have cW : ContinuousOn W UnitCircle :=
    (continuousOn_const.mul (continuous_re.comp_continuousOn cH)).smul
      (continuous_conj.comp_continuousOn cP)
  have H0 : H 0 = (s : ℂ) := by simp [H, dslope_same, hderiv]
  have nonnegH (z : ℂ) (hz : z ∈ UnitCircle) : 0 ≤ (H z).re := by
    have Hrew : H z = 1 - conj z * F z + (conj z * F 0 - conj (conj z * F 0)) := by
      dsimp only [H]
      rw [dslope_on_unitCircle _ hz, map_mul, conj_conj]
      ring
    have hnorm : ‖conj z * F z‖ ≤ 1 := by
      rw [norm_mul, norm_conj, (mem_unitCircle_iff _).1 hz, one_mul]
      exact hUnitF z hz
    have hreal := (re_le_norm (conj z * F z)).trans hnorm
    rw [Hrew]
    simp only [add_re, sub_re, one_re, conj_re, sub_self, add_zero]
    exact sub_nonneg.mpr hreal
  have calcW : EqOn W (fun z => conj (K z) - J z) UnitCircle := by
    intro z hz
    have hz' : conj z * z = 1 := by
      rw [unitCircle_conj_eq_inv hz, inv_mul_cancel₀ (unitCircle_ne_zero hz)]
    have zP : z * conj (P z) = z * conj (P 0) + conj (dslope P 0 z) := by
      rw [dslope_on_unitCircle _ hz, map_mul, map_sub, conj_conj, mul_sub]
      ring
    have hp : H z * conj (P z) =
        conj (P z) - F z * conj (z * P z) + F 0 * conj (z * P z) -
          conj (F 0) * (z * conj (P z)) := by
      dsimp only [H]
      rw [dslope_on_unitCircle _ hz, map_mul]
      ring
    dsimp only [W]
    rw [Complex.real_smul, ← add_conj, add_mul, hp, horth _ hz, zP]
    simp only [K, J, map_add, map_sub, map_mul, map_one, conj_conj]
    ring
  have hbound := boundaryAverage_norm_le cW cQ (fun z hz => by
    change ‖(2 * (H z).re : ℝ) • conj (P z)‖ ≤ (2 * H z).re
    rw [norm_smul, norm_conj, hUnitP _ hz, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [nonnegH z hz])]
    norm_num [Complex.mul_re])
  have cKconj : ContinuousOn (fun z => conj (K z)) UnitCircle := continuous_conj.comp_continuousOn cK
  rw [boundaryAverage_congr calcW, boundaryAverage_sub cKconj cJ,
    boundaryAverage_conj cK, boundaryAverage_of_differentiableOn hdK,
    boundaryAverage_of_differentiableOn hdJ, boundaryAverage_of_differentiableOn hdQ] at hbound
  have K0 : K 0 = (1 + (s : ℂ)) * P 0 - F 0 * deriv P 0 := by
    simp [K, H0, hG0, dslope_same]
  have J0 : J 0 = 0 := by simp [J]
  have Q0 : (Q 0).re = 2*s := by simp [Q, H0, Complex.mul_re]
  rw [J0, sub_zero, norm_conj, K0, Q0] at hbound
  have Hfinal : ‖(1 + (s : ℂ)) * P 0‖ ≤
      ‖(1 + (s : ℂ)) * P 0 - F 0 * deriv P 0‖ + ‖F 0 * deriv P 0‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le ((1 + (s : ℂ)) * P 0 - F 0 * deriv P 0) (F 0 * deriv P 0))
  rw [norm_mul, show (1 + (s : ℂ)) = (((1 + s) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul] at Hfinal
  push_cast at Hfinal
  nlinarith only [Hfinal, hbound]

end Tridisk
