import Tridisk.Homogeneous.BalancedSingletonData
import Tridisk.Homogeneous.BalancedSingletonFormula
import Tridisk.Homogeneous.BalancedProbeSeparation

/-! The small positive phase regime is contradicted by two opposite
singleton probes selected at the extreme cosine coordinates. -/

namespace Tridisk.Certificates.BalancedPlane

open ComplexConjugate Real

theorem balanced_small_phase_impossible (θ h : ℝ) (l : ℂ)
    (hθ : θ ∈ Set.Icc 0 (π/6)) (hh : 0 < h) (hh' : h ≤ 1/16)
    (hn : ∀ z : Torus 3, ‖planeForm θ ((cayley h)^2) l z.val‖ ≤ rho) : False := by
  let w := equilateralPhase
  let g := cayley h
  let A := singletonCenter.re
  let B := -singletonCenter.im
  let S := ‖singletonFactor w‖
  let lo := -(1/2)*cos (2*θ)-(Real.sqrt 3/2)*sin (2*θ)
  let hi := cos (2*θ)
  have hw : ‖w‖ = 1 := equilateralPhase_norm
  have hwc : ‖conj w‖ = 1 := by rw [Complex.norm_conj, hw]
  have hg : ‖g‖ = 1 := norm_cayley h
  have hgnz : g ≠ 0 := by intro e; simp [e] at hg
  have hw2 : w+2 ≠ 0 := by
    intro hz
    have H : w = -(2:ℂ) := by linear_combination hz
    rw [H, norm_neg] at hw
    norm_num at hw
  have hw2c : conj w+2 ≠ 0 := by
    have H : conj (w+2) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw2
    simpa [Complex.conj_ofNat] using H
  have hV : ‖singletonFactor (conj w)‖ = S := by
    change ‖singletonFactor (conj w)‖ = ‖singletonFactor w‖
    rw [← Complex.norm_conj (singletonFactor w)]
    congr 1
    simp [singletonFactor, Complex.conj_ofNat]
  have hS : 0 < S := norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hw2))
  have hSB : S*B = rho := by
    change ‖(1/9 : ℂ)*(w+2)^2‖*(-singletonCenter.im) = rho
    exact singleton_norming_radius_explicit
  have hB : 0 < B := neg_pos.mpr singletonCenter_im_neg
  have hA : 0 ≤ A := by
    dsimp [A]
    rw [singletonCenter_real, lambdaStar_formula]
    have hn' : Real.sqrt 13-11 ≤ 0 := by linarith [sqrtThirteen_bounds.2]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hn' (by linarith [Real.sqrt_nonneg 13]))
  have hC : singletonCenterOf w = (A:ℂ)-(B:ℂ)*Complex.I := by
    change singletonCenter = _
    apply Complex.ext <;> simp [A,B,Complex.mul_re,Complex.mul_im]
  have hCc : singletonCenterOf (conj w) = (A:ℂ)+(B:ℂ)*Complex.I := by
    have H : singletonCenterOf (conj w) = conj (singletonCenterOf w) := by
      simp [singletonCenterOf, Complex.conj_ofNat]
    rw [H,hC]
    simp
  have ht : 3/2 ≤ hi-lo := by
    have hc : 1/2 ≤ cos (2*θ) := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [pi_pos]) (by linarith [hθ.2])
    have hs : 0 ≤ sin (2*θ) := sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2,pi_pos])
    have H := balanced_canonical_cosine_span hc hs (cos_sq_add_sin_sq _)
    dsimp [hi,lo]
    linarith only [H]
  have hsg : 0 ≤ g.im := by
    change 0 ≤ 2*h/(1+h^2)
    positivity
  have hpRaw := hn (singletonAt 1 (conj w) hwc)
  have hmRaw := hn (singletonAt 0 w hw)
  rw [show (1:Fin 3) = (1:Fin 2).castSucc by decide,
    singleton_plane_normed_value θ g l (conj w) hg hwc hw2c 1] at hpRaw
  rw [show (0:Fin 3) = (0:Fin 2).castSucc by decide,
    singleton_plane_normed_value θ g l w hg hw hw2 0] at hmRaw
  simp only [if_neg (by decide : (1:Fin 2) ≠ 0), hCc, norm_mul, hV, ← hSB] at hpRaw
  simp only [if_pos rfl, hC, norm_mul, ← hSB] at hmRaw
  have hp (c : ℂ) (s : ℝ)
      (H : ‖l+c*g*((g.re:ℂ)-(s:ℂ)*(g.im:ℂ)*Complex.I)‖ ≤ B) :
      ‖l/g+c*((g.re:ℂ)-(s:ℂ)*(g.im:ℂ)*Complex.I)‖ ≤ B := by
    have he : l+c*g*((g.re:ℂ)-(s:ℂ)*(g.im:ℂ)*Complex.I) =
        g*(l/g+c*((g.re:ℂ)-(s:ℂ)*(g.im:ℂ)*Complex.I)) := by
      rw [mul_add, mul_comm g (l/g), div_mul_cancel₀ _ hgnz]
      ring
    rwa [he, norm_mul, hg, one_mul] at H
  have HH := balanced_opposite_centers_bound A B g.re g.im lo hi B (l/g) hA hsg ht
    (hp _ _ (le_of_mul_le_mul_left hpRaw hS)) (hp _ _ (le_of_mul_le_mul_left hmRaw hS))
  have H := balanced_small_phase_bound hB hh hh' singletonCenter_smallPhase_ratio
  exact (not_lt_of_ge HH) H

end Tridisk.Certificates.BalancedPlane
