import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-!
# Disk Möbius maps and the Schwarz–Pick estimate at zero
-/

namespace Tridisk

open Metric Set
open scoped ComplexConjugate Topology

/-- Send zero to (a) by a disk automorphism after multiplying by (b). -/
noncomputable def diskMobius (a b t : ℂ) : ℂ :=
  (a + b * t) / (1 + conj a * b * t)

@[simp] theorem diskMobius_zero (a b : ℂ) : diskMobius a b 0 = a := by simp [diskMobius]

theorem diskMobius_denom_ne_zero {a b t : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) : 1 + conj a * b * t ≠ 0 := by
  have hb' : ‖b‖ * ‖t‖ ≤ 1 := mul_le_one₀ hb (norm_nonneg _) ht
  have h : ‖conj a * b * t‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans_lt ha
  intro h0
  have h' : conj a * b * t = -1 := eq_neg_of_add_eq_zero_right h0
  simp [h'] at h

private theorem diskMobius_defect (a w : ℂ) :
    ‖1 + conj a * w‖ ^ 2 - ‖a + w‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_conj, map_mul, Complex.conj_conj, one_mul, Complex.normSq_one]
  ring

theorem diskMobius_norm_le_one {a b t : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) : ‖diskMobius a b t‖ ≤ 1 := by
  have hbt : ‖b * t‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hb (norm_nonneg _) ht
  have h := diskMobius_defect a (b*t)
  have hpos : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b * t‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg (b*t)])
  rw [diskMobius, norm_div, div_le_one (norm_pos_iff.mpr (diskMobius_denom_ne_zero ha hb ht))]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [mul_assoc]
  linarith

theorem diskMobius_norm_lt_one {a b t : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1)
    (ht : ‖t‖ < 1) : ‖diskMobius a b t‖ < 1 := by
  have hbt : ‖b * t‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt ht
  have h := diskMobius_defect a (b*t)
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖b * t‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg (b*t)])
  rw [diskMobius, norm_div, div_lt_one (norm_pos_iff.mpr (diskMobius_denom_ne_zero ha hb ht.le))]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), mul_assoc]
  linarith

theorem hasDerivAt_diskMobius (a b t : ℂ) (h : 1 + conj a * b * t ≠ 0) :
    HasDerivAt (diskMobius a b) (((1 - (‖a‖ : ℂ) ^ 2) * b) / (1 + conj a * b * t) ^ 2) t := by
  have hnum : HasDerivAt (fun z : ℂ => a + b * z) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hden : HasDerivAt (fun z : ℂ => 1 + conj a * b * z) (conj a * b) t := by
    simpa using ((hasDerivAt_id t).const_mul (conj a * b)).const_add 1
  convert hnum.div hden h using 1
  rw [← Complex.conj_mul']
  ring

theorem hasDerivAt_diskMobius_zero (a b : ℂ) :
    HasDerivAt (diskMobius a b) ((1 - (‖a‖ : ℂ)^2) * b) 0 := by
  simpa using hasDerivAt_diskMobius a b 0 (by simp)

theorem differentiableOn_diskMobius {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    DifferentiableOn ℂ (diskMobius a b) (closedBall 0 1) := by
  intro t ht
  have ht' : ‖t‖ ≤ 1 := by simpa using ht
  exact (hasDerivAt_diskMobius a b t (diskMobius_denom_ne_zero ha hb ht')).differentiableAt.differentiableWithinAt

private theorem hasDerivAt_diskMobius_cancel {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (diskMobius (-a) 1) ((1 - (‖a‖ : ℂ) ^ 2)⁻¹) a := by
  have hh := hasDerivAt_diskMobius (-a) 1 a
    (diskMobius_denom_ne_zero (by simpa using ha) (by simp) ha.le)
  simp only [norm_neg, map_neg, mul_one, neg_mul, Complex.conj_mul'] at hh
  have hn : (1 - (‖a‖ : ℂ)^2) ≠ 0 := by
    have hr : 0 < (1 - ‖a‖^2 : ℝ) := by nlinarith [norm_nonneg a]
    exact_mod_cast hr.ne'
  convert hh using 1
  rw [← sub_eq_add_neg]
  field_simp
  ring

/-- The derivative bound also applies to functions taking values in the closed
disk. If a boundary value is attained in the open domain, the maximum modulus
principle makes the function constant there. -/
theorem schwarzPick_at_zero {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1) :
    ‖deriv f 0‖ ≤ 1 - ‖f 0‖^2 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := by simp
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hconst (z : ℂ) (hz : z ∈ ball 0 1) (hz' : ‖f z‖ = 1) :
      EqOn f (fun _ => f z) (ball 0 1) := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hd hz
    intro w hw
    change ‖f w‖ ≤ ‖f z‖
    exact (hf w (by simpa using hw)).trans_eq hz'.symm
  by_cases hboundary : ∃ z ∈ ball (0 : ℂ) 1, ‖f z‖ = 1
  · obtain ⟨z, hz, hz'⟩ := hboundary
    have he := hconst z hz hz'
    have hd0 : HasDerivAt f 0 0 :=
      (hasDerivAt_const 0 (f z)).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, hnhds, he⟩)
    rw [hd0.deriv, he h0, hz']
    norm_num
  · have hlt (z : ℂ) (hz : z ∈ ball 0 1) : ‖f z‖ < 1 :=
      lt_of_le_of_ne (hf z (by simpa using hz)) (fun h => hboundary ⟨z, hz, h⟩)
    let g := diskMobius (-f 0) 1 ∘ f
    have hg : DifferentiableOn ℂ g (ball 0 1) := by
      refine (differentiableOn_diskMobius (by simpa using hlt 0 h0) (by simp)).comp hd ?_
      intro z hz
      simpa using (hlt z hz).le
    have hgmap : MapsTo g (ball 0 1) (ball 0 1) := by
      intro z hz
      simpa only [mem_ball_zero_iff] using diskMobius_norm_lt_one
        (a := -f 0) (b := 1) (by simpa using hlt 0 h0) (by simp) (hlt z hz)
    have hg0 : g 0 = 0 := by simp [g, Function.comp_def,diskMobius]
    have hgb := Complex.norm_deriv_le_one_of_mapsTo_ball hg hgmap hg0 zero_lt_one
    have hdf := (hd.differentiableAt hnhds).hasDerivAt
    have hgd := (hasDerivAt_diskMobius_cancel (hlt 0 h0)).comp 0 hdf
    have hpos : 0 < (1 - ‖f 0‖^2 : ℝ) := by nlinarith [hlt 0 h0, norm_nonneg (f 0)]
    rw [show deriv g 0 = (1 - (‖f 0‖ : ℂ)^2)⁻¹ * deriv f 0 from hgd.deriv,
      norm_mul, norm_inv, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_eq_div, div_le_one hpos] at hgb
    exact hgb

end Tridisk
