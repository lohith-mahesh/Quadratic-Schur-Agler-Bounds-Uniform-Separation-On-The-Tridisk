import Tridisk.MixedDegree.FullSymmetricRepresentation
import Tridisk.Certificates.SymmetricLargeWitness

/-! Scalar bounds on the four coefficient parameters used by the free
mean/variance and exact rational witness arguments. -/

namespace Tridisk

open scoped Matrix ENNReal
open MvPolynomial

private theorem norm_quadratic_extract (c L Q : ℂ) {S : ℝ}
    (h : ∀ z : ℂ, ‖z‖=1 → ‖c+L*z+Q*z^2‖ ≤ S) :
    ‖c‖ ≤ S ∧ ‖L‖ ≤ S ∧ ‖Q‖ ≤ S := by
  let f (z : ℂ) := c+L*z+Q*z^2
  have h₀ : ‖f 1‖ ≤ S := h 1 norm_one
  have h₁ : ‖f (-1)‖ ≤ S := h (-1) (by simp)
  have h₂ : ‖f Complex.I‖ ≤ S := h Complex.I (by simp)
  have h₃ : ‖f (-Complex.I)‖ ≤ S := h (-Complex.I) (by simp)
  have hC : (4 : ℂ)*c = f 1 + f (-1) + f Complex.I + f (-Complex.I) := by
    simp [f,Complex.I_sq]
    ring
  have hL : (2 : ℂ)*L = f 1 - f (-1) := by
    dsimp [f]
    ring
  have hQ : (4 : ℂ)*Q = f 1 + f (-1) - (f Complex.I + f (-Complex.I)) := by
    simp [f,Complex.I_sq]
    ring
  have hsum : ‖f 1 + f (-1)‖ ≤ 2*S :=
    (norm_add_le _ _).trans (by linarith only [h₀,h₁])
  have hsum' : ‖f Complex.I + f (-Complex.I)‖ ≤ 2*S :=
    (norm_add_le _ _).trans (by linarith only [h₂,h₃])
  constructor
  · have H : ‖(4 : ℂ)*c‖ ≤ 4*S := by
      rw [hC]
      rw [add_assoc (f 1+f (-1))]
      exact (norm_add_le _ _).trans (by linarith only [hsum,hsum'])
    rw [norm_mul] at H
    norm_num at H
    linarith only [H]
  constructor
  · have H : ‖(2 : ℂ)*L‖ ≤ 2*S := by
      rw [hL]
      exact (norm_sub_le _ _).trans (by linarith only [h₀,h₁])
    rw [norm_mul] at H
    norm_num at H
    linarith only [H]
  · have H : ‖(4 : ℂ)*Q‖ ≤ 4*S := by
      rw [hQ]
      exact (norm_sub_le _ _).trans (by linarith only [hsum,hsum'])
    rw [norm_mul] at H
    norm_num at H
    linarith only [H]

theorem fullSymmetric_scalar_allEqual (a b ℓ c : ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c+(3*ℓ)*z+(3*(a+2*b))*z^2‖ ≤ scalarNormReal (fullSymmetricPolynomial a b ℓ c) := by
  let w : Torus 3 := ⟨fun _ => z,fun _ => hz⟩
  have H := torus_eval_le_scalarNormReal (fullSymmetricPolynomial a b ℓ c) w
  rw [eval_fullSymmetricPolynomial] at H
  have he : fullSymmetricMean w.val = z := by
    change (z+z+z)/3=z
    ring
  have hv : fullSymmetricVariance w.val = 0 := by
    change (z^2+z^2+z^2)/3-(fullSymmetricMean w.val)^2=0
    rw [he]
    ring
  simpa only [he,hv,mul_zero,add_zero] using H

theorem fullSymmetric_scalar_quadratic_le (a b ℓ c : ℂ) :
    scalarNormReal (quadraticPolynomial (symmetricCoefficients a b)) ≤
      scalarNormReal (fullSymmetricPolynomial a b ℓ c) := by
  let p := fullSymmetricPolynomial a b ℓ c
  have hS : 0 ≤ scalarNormReal p := ENNReal.toReal_nonneg
  have hp (z : Torus 3) : ‖eval z.val (quadraticPolynomial (symmetricCoefficients a b))‖
      ≤ scalarNormReal p := by
    let f (r : ℂ) := eval (fun i => r*z.val i) p
    have hb (r : ℂ) (hr : ‖r‖=1) : ‖f r‖ ≤ scalarNormReal p :=
      torus_eval_le_scalarNormReal p
        ⟨fun i => r*z.val i,fun i => by rw [norm_mul,hr,z.property,one_mul]⟩
    let L := ℓ*(z.val 0+z.val 1+z.val 2)
    let Q := eval z.val (quadraticPolynomial (symmetricCoefficients a b))
    have he (r : ℂ) : f r = c+L*r+Q*r^2 := by
      simp [f,p,fullSymmetricPolynomial,eval_symmetricMixedPolynomial,eval_symmetricCoefficients,
        symmetricQuadratic,L,Q]
      ring
    exact (norm_quadratic_extract c L Q (fun r hr => by rw [← he]; exact hb r hr)).2.2
  apply (ENNReal.ofReal_le_ofReal_iff hS).1
  rw [ofReal_scalarNormReal,polydiskNorm_eq_torusNorm]
  exact iSup_le fun z => ENNReal.ofReal_le_ofReal (hp z)

theorem fullSymmetric_scalar_K_le (a b ℓ c : ℂ) :
    ‖3*(a-b)‖ ≤ gamma * scalarNormReal (fullSymmetricPolynomial a b ℓ c) := by
  have h := (symmetricQuadratic_scalar_lower a b).trans (fullSymmetric_scalar_quadratic_le a b ℓ c)
  rw [rho,one_div,inv_mul_eq_div] at h
  rw [norm_mul]
  norm_num
  exact (div_le_iff₀ gamma_pos).1 h |>.trans_eq (mul_comm _ _)

theorem fullSymmetric_coeffBound (a b ℓ c : ℂ) :
    SymmetricLarge.coeffBound ![c,3*ℓ,3*(a+2*b),3*(a-b)]
      (scalarNormReal (fullSymmetricPolynomial a b ℓ c)) := by
  have H := norm_quadratic_extract c (3*ℓ) (3*(a+2*b)) (fullSymmetric_scalar_allEqual a b ℓ c)
  intro i
  fin_cases i
  · simpa [SymmetricLarge.weight] using H.1
  · simpa [SymmetricLarge.weight] using H.2.1
  · simpa [SymmetricLarge.weight] using H.2.2
  · have hg : gamma ≤ 5/4 := by linarith only [gamma_bounds.2]
    have hv := (fullSymmetric_scalar_K_le a b ℓ c).trans
      (mul_le_mul_of_nonneg_right hg ENNReal.toReal_nonneg)
    simpa [SymmetricLarge.weight] using hv

theorem fullSymmetric_torusBound (a b ℓ c : ℂ) :
    SymmetricLarge.torusBound ![c,3*ℓ,3*(a+2*b),3*(a-b)]
      (scalarNormReal (fullSymmetricPolynomial a b ℓ c)) := by
  intro z w hz hw
  let v : Torus 3 := ⟨![z,z,w*z],by intro i; fin_cases i <;> simp [hz,hw,norm_mul]⟩
  have H := torus_eval_le_scalarNormReal (fullSymmetricPolynomial a b ℓ c) v
  rw [eval_fullSymmetricPolynomial] at H
  convert H using 1
  congr 1
  simp [Fin.sum_univ_four,SymmetricLarge.evaluation,fullSymmetricVariance,fullSymmetricMean,v]
  ring

end Tridisk
