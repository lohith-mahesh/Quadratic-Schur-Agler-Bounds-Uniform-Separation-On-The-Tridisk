import Tridisk.Homogeneous.AlignedProbe
import Tridisk.Homogeneous.BrickmanTorus
import Tridisk.Homogeneous.RankTwoUpper
import Tridisk.Homogeneous.TriangleBalanceReduction

/-! The real scalar certificate forces balance on a normalized tridisk
quadratic. Verification of the five range tests is kept separate. -/

namespace Tridisk

open scoped Matrix ENNReal
open Certificates.TriangleDerivativeChecks

private theorem third_row_mass_eq_one (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1) :
    (∑ j, ‖W 2 j‖ ^ 2) = 1 := by
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => (A 2 2).re) hW
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    ← Complex.sq_norm] using h

theorem weighted_form_balanced_of_scalar_le
    (hc : TriangleChecksPass) (hcval : probeG 0 0 = rho) (hcdx : (probeGJet 0 0).dx = 0)
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (hW' : Wᴴ * W = 1) (d : Fin 3 → ℝ) (t r : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hd : ∀ j, 0 < d j) (hD : ∑ j, d j = 1)
    (hm : ∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1-r) * ‖W 1 j‖ ^ 2)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2)
    (hS : polydiskNorm p ≤ ENNReal.ofReal rho) :
    ∀ j, d j = 1/3 ∧ ‖W 2 j‖ ^ 2 = 1/3 := by
  let R := weightedTriangleMatrix W d
  let a (j : Fin 3) := ‖R 2 j‖
  let e (j : Fin 3) := ‖W 2 j‖ ^ 2
  have hρ : 0 ≤ rho := by linarith [rho_bounds.1]
  have hT : t ≤ rho := (ENNReal.ofReal_le_ofReal_iff hρ).mp
    ((polydiskNorm_ge_third_takagi p W hW d r t ⟨hr.le,hr'.le⟩ ht ht' hD hd hm hq).trans hS)
  have hsum : ∑ j, a j ≤ 1 := weighted_row_norms_sum W hW d (fun j => (hd j).le) hD
  have hE : ∑ j, e j = 1 := third_row_mass_eq_one W hW
  have ha (j : Fin 3) : a j ^ 2 = d j * e j := by
    simp only [a, e, R, weightedTriangleMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hd j).le, mul_comm]
  have hR (z : Torus 3) : R *ᵥ z.val = weightedUnitaryCoordinates W d z.val :=
    weightedTriangleMatrix_mulVec W d z.val
  obtain ⟨z₁,z₂,hY₁,hY₂,hsg₁,hsg₂⟩ := exists_weighted_torus_closures W hW d r hr hr' hd hm
  have hnz : ∃ j, R 2 j ≠ 0 := by
    by_contra! h
    have hzero (j : Fin 3) : e j = 0 := by
      have hh := ha j
      have ha0 : a j = 0 := by simp [a,h j]
      rw [ha0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (hd j).ne'
    simp [hzero] at hE
  have hpos (j : Fin 3) : R 2 j ≠ 0 := by
    intro hz
    obtain ⟨z,hz',hz0⟩ := exists_degenerate_side_point R j hz hnz z₁ z₂ hY₁ hY₂ hsg₁ hsg₂
    rw [hR z] at hz0
    have h := polydiskNorm_coarse_of_triangle_zero p W hW' d (fun i => (hd i).le) hD t ht hq z hz'
    rw [hz0, norm_zero] at h
    norm_num at h
    have H := (ENNReal.ofReal_le_ofReal_iff hρ).mp (by simpa using h.trans hS :
      ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal rho)
    linarith [rho_bounds.2]
  have hh (j : Fin 3) : ∃ h : ℝ, triangleMinSide ≤ h ∧ h ≤ (∑ i, a i) - 2*a j ∧
      probeF h (a j) (d j) ≤ rho := by
    obtain ⟨z,h,hn,hupper,hpair,hA,hY⟩ :=
      exists_distinguished_side_point R j hpos z₁ z₂ hY₁ hY₂ hsg₁ hsg₂
    have hY' : weightedUnitaryCoordinates W d z.val 2 = (h : ℂ) := (congrFun (hR z) 2).symm.trans hY
    have H := polydiskNorm_coarse_of_triangle_zero p W hW' d (fun i => (hd i).le) hD t ht hq z hpair
    rw [hY', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at H
    have hlow := triangleMinSide_le_of_coarse hn hT le_rfl ((ENNReal.ofReal_le_ofReal_iff hρ).mp (H.trans hS))
    have hap : 0 < a j := norm_pos_iff.mpr (hpos j)
    have hlt : h < 1 := by
      change h ≤ (∑ i, a i) - 2*a j at hupper
      linarith
    exact ⟨h,hlow,hupper,probeF_le_of_distinguished_side p W hW'
      d (fun i => (hd i).le) hD t rho hq (triangle_scalar_at_most_rho hS) j z
      ⟨triangleMinSide_pos.trans_le hlow,hlt⟩ hap hpair hA hY⟩
  choose h hmin hmax hprobe using hh
  have H := balanced_of_triangle_probes hc hcval hcdx (fun j => (hd j).le)
    (fun j => sq_nonneg ‖W 2 j‖) hD hE ha hsum hmin hmax hprobe
  exact fun j => (H j).2

end Tridisk
