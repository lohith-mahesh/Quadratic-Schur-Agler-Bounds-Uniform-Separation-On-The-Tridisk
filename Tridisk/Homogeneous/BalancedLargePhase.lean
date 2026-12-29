import Tridisk.Certificates.BalancedPlane
import Tridisk.Homogeneous.BalancedPlaneEdges

/-! The large half-angle regime is excluded by one exact torus point. -/

namespace Tridisk.Certificates.BalancedPlane

open ComplexConjugate

private noncomputable def rootOfUnity : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

private theorem rootOfUnity_norm : ‖rootOfUnity‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only [rootOfUnity]
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private noncomputable def cubePoint : Torus 3 := ⟨![1, rootOfUnity, conj rootOfUnity],
  fun j => by fin_cases j <;> simp [rootOfUnity_norm]⟩

private theorem cubePoint_sum (z : Fin 3 → ℂ) (hz : z = cubePoint.val) :
    z 0 + (z 1 + z 2) = 0 := by
  subst z
  change (1 : ℂ) + (rootOfUnity + conj rootOfUnity) = 0
  apply Complex.ext <;> norm_num [rootOfUnity]

private theorem cubePoint_difference :
    cubePoint.val 1 - cubePoint.val 2 = (Real.sqrt 3 : ℂ) * Complex.I := by
  change rootOfUnity - conj rootOfUnity = _
  apply Complex.ext <;> norm_num [rootOfUnity, Complex.mul_re, Complex.mul_im]

private theorem cubePoint_symmetric :
    2 * cubePoint.val 0 - (cubePoint.val 1 + cubePoint.val 2) = 3 := by
  have h := cubePoint_sum cubePoint.val rfl
  change 1 + _ = 0 at h
  change 2 * 1 - _ = 3
  linear_combination -h

private theorem norm_one_sub_sq_cayley (h : ℝ) (hh : 0 ≤ h) :
    ‖1 - cayley h ^ 2‖ = 2 * (cayley h).im := by
  let u := cayley h
  have hu : ‖u‖ = 1 := norm_cayley h
  have he : u * conj u = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu]
    norm_num
  have hpart : conj u - u = (-2 * u.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  change ‖1-u^2‖ = 2 * u.im
  rw [pow_two, ← he, ← mul_sub, norm_mul, hu, one_mul, hpart, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · ring
  · have hnu : 0 ≤ u.im := by change 0 ≤ 2*h/(1+h^2); positivity
    linarith

/-- At the cube-root configuration the balanced polynomial has modulus
exactly the sine of the leading phase separation. -/
theorem large_phase_cubePoint_norm (r h : ℝ) (w : ℂ) (hh : 0 ≤ h) :
    ‖F r h cubePoint.val + w * V cubePoint.val‖ = 2 * h / (1 + h^2) := by
  let z := cubePoint.val
  let C := cayley r
  let g := cayley h
  have hr : ‖C‖ = 1 := norm_cayley r
  have hV : V z = 0 := by simp [V, cubePoint_sum z rfl]
  let Q : ℝ := Real.sqrt (3/2)
  have hQ : Q^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hU : (Real.sqrt (1/6) : ℂ) * (2 * z 0 - (z 1 + z 2)) = (Q : ℂ) := by
    rw [cubePoint_symmetric]
    have he : Real.sqrt (1/6) * 3 = Q := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/6)
      rw [hQ, mul_pow, hs]
      norm_num
    exact_mod_cast he
  have hW : (Real.sqrt (1/2) : ℂ) * (z 1 - z 2) = (Q : ℂ) * Complex.I := by
    rw [cubePoint_difference, ← mul_assoc]
    have he : Real.sqrt (1/2) * Real.sqrt 3 = Q := by
      unfold Q
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
      ring_nf
    simpa only [Complex.ofReal_mul] using congrArg (fun x : ℝ => (x : ℂ) * Complex.I) he
  have hF : F r h z = (1/2 : ℂ) * C^2 * (1-g^2) := by
    change (1/3 : ℂ) * (((C.re : ℂ) *
        ((Real.sqrt (1/6) : ℂ) * (2*z 0-(z 1+z 2))) +
        (C.im : ℂ) * ((Real.sqrt (1/2) : ℂ) * (z 1-z 2)))^2 +
      g^2 * (-((C.im : ℂ) * ((Real.sqrt (1/6) : ℂ) * (2*z 0-(z 1+z 2)))) +
        (C.re : ℂ) * ((Real.sqrt (1/2) : ℂ) * (z 1-z 2)))^2) = _
    rw [hU,hW]
    have hC : (C.re : ℂ) + (C.im : ℂ) * Complex.I = C := Complex.re_add_im C
    have hx : (C.re : ℂ)*(Q:ℂ)+(C.im:ℂ)*((Q:ℂ)*Complex.I) = (Q:ℂ)*C := by
      conv_rhs => rw [← hC]
      ring
    have hy : -((C.im : ℂ)*(Q:ℂ))+(C.re:ℂ)*((Q:ℂ)*Complex.I) =
        (Q:ℂ)*C*Complex.I := by
      conv_rhs => rw [← hC]
      linear_combination -(Q:ℂ)*(C.im:ℂ)*Complex.I_sq
    rw [hx,hy, mul_pow, mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hQ]
    norm_num
    ring
  change ‖F r h z + w * V z‖ = _
  rw [hF,hV,mul_zero,add_zero,norm_mul,norm_mul,norm_pow,hr,one_pow,mul_one,
    norm_one_sub_sq_cayley h hh]
  simp [cayley, norm_div]

theorem large_phase_excluded (r h : ℝ) (hh : 9/16 ≤ h) (hh' : h ≤ 1) (w : ℂ) :
    ∃ z : Torus 3, rho < ‖F r h z.val + w * V z.val‖ := by
  refine ⟨cubePoint, ?_⟩
  rw [large_phase_cubePoint_norm r h w (by linarith)]
  exact balanced_large_phase_bound hh hh'

end Tridisk.Certificates.BalancedPlane
