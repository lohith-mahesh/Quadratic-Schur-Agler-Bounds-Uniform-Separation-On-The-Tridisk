import Tridisk.Homogeneous.BalancedOrbit
import Tridisk.Homogeneous.NormalizedOptimalGram

/-! Lift normalized homogeneous rigidity to the scale-free sharp
inequality and its equality characterization. -/

namespace Tridisk

open scoped ENNReal Matrix

/-- The normalized case remaining after the geometric and scalar proof. -/
def NormalizedHomogeneousRigidity : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm →
    schurAglerNorm (quadraticPolynomial A) = 1 →
    polydiskNorm (quadraticPolynomial A) ≤ ENNReal.ofReal rho →
    IsEquilateralOrbit (quadraticPolynomial A) ∧
      polydiskNorm (quadraticPolynomial A) = ENNReal.ofReal rho

private theorem gamma_rho_exact : ENNReal.ofReal gamma * ENNReal.ofReal rho = 1 := by
  rw [← ENNReal.ofReal_mul gamma_pos.le]
  unfold rho
  rw [mul_one_div_cancel gamma_pos.ne', ENNReal.ofReal_one]

private theorem orbit_norm_equality {p : Polynomial 3} (hp : IsEquilateralOrbit p) :
    schurAglerNorm p = ENNReal.ofReal gamma * polydiskNorm p := by
  obtain ⟨c,r,_,hr,rfl⟩ := hp
  rw [schurAglerNorm_const_mul, polydiskNorm_const_mul, schurAglerNorm_coordinateRotation _ _ hr,
    polydiskNorm_coordinateRotation _ _ hr, equilateralPolynomial_schurAgler,
    polydiskNorm_eq_torusNorm, equilateralPolynomial_torusNorm]
  have h : ENNReal.ofReal gamma * ENNReal.ofReal (3 * (alpha + 1) / gamma) =
      ENNReal.ofReal (3 * (alpha + 1)) := by
    rw [← ENNReal.ofReal_mul gamma_pos.le]
    congr 1
    field_simp [gamma_pos.ne']
  rw [mul_left_comm, h]

private theorem normalized_comparison (hr : NormalizedHomogeneousRigidity)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (hSA : schurAglerNorm (quadraticPolynomial A) = 1) :
    ENNReal.ofReal rho ≤ polydiskNorm (quadraticPolynomial A) := by
  by_cases h : polydiskNorm (quadraticPolynomial A) ≤ ENNReal.ofReal rho
  · rw [(hr A hA hSA h).2]
  · exact le_of_lt (lt_of_not_ge h)

theorem homogeneous_comparison_of_rigidity (hr : NormalizedHomogeneousRigidity)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    schurAglerNorm (quadraticPolynomial A) ≤ ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) := by
  by_cases hp : quadraticPolynomial A = 0
  · rw [hp, show schurAglerNorm (0 : Polynomial 3) = 0 by
      simpa using schurAglerNorm_const_mul (0:ℂ) (0:Polynomial 3)]
    exact zero_le _
  obtain ⟨c,hc,hcn⟩ := exists_normalizing_quadraticScale A hp
  let B : Matrix (Fin 3) (Fin 3) ℂ := (c:ℂ) • A
  have hB : B.IsSymm := by
    change ((c:ℂ) • A)ᵀ = (c:ℂ) • A
    rw [Matrix.transpose_smul,hA]
  have hBn : schurAglerNorm (quadraticPolynomial B) = 1 := hcn
  have hscale : quadraticPolynomial B = MvPolynomial.C (c:ℂ) * quadraticPolynomial A :=
    quadraticPolynomial_scale A (c:ℂ)
  have h := normalized_comparison hr B hB hBn
  rw [hscale, polydiskNorm_const_mul] at h
  rw [hscale, schurAglerNorm_const_mul] at hBn
  have hz : ENNReal.ofReal ‖(c:ℂ)‖ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hc.ne'))
  apply (ENNReal.mul_le_mul_left hz ENNReal.ofReal_ne_top).mp
  rw [hBn, mul_left_comm]
  exact gamma_rho_exact.symm.trans_le (mul_le_mul_left' h _)

theorem homogeneous_equality_of_rigidity (hr : NormalizedHomogeneousRigidity)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hp : quadraticPolynomial A ≠ 0) :
    schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) ↔
      IsEquilateralOrbit (quadraticPolynomial A) := by
  refine ⟨fun h => ?_, orbit_norm_equality⟩
  obtain ⟨c,hc,hcn⟩ := exists_normalizing_quadraticScale A hp
  let B : Matrix (Fin 3) (Fin 3) ℂ := (c:ℂ) • A
  have hB : B.IsSymm := by
    change ((c:ℂ) • A)ᵀ = (c:ℂ) • A
    rw [Matrix.transpose_smul,hA]
  have hBn : schurAglerNorm (quadraticPolynomial B) = 1 := hcn
  have hscale : quadraticPolynomial B = MvPolynomial.C (c:ℂ) * quadraticPolynomial A :=
    quadraticPolynomial_scale A (c:ℂ)
  have hnorm : polydiskNorm (quadraticPolynomial B) = ENNReal.ofReal rho := by
    have h' : ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial B) = 1 := by
      rw [hscale, polydiskNorm_const_mul, mul_left_comm, ← h, ← schurAglerNorm_const_mul, ← hscale]
      exact hBn
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr gamma_pos)
      ENNReal.ofReal_ne_top).mp (h'.trans gamma_rho_exact.symm)
  obtain ⟨z,r,hz,hr',hP⟩ := (hr B hB hBn hnorm.le).1
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨(c:ℂ)⁻¹*z,r,mul_ne_zero (inv_ne_zero hc') hz,hr',?_⟩
  rw [hscale] at hP
  have H := congrArg (fun p => MvPolynomial.C ((c:ℂ)⁻¹)*p) hP
  dsimp only at H
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul,
    ← mul_assoc, ← map_mul] at H
  exact H

end Tridisk
