import Tridisk.MixedDegree.TwoRows
import Tridisk.MixedDegree.HomogeneousLift
import Tridisk.Homogeneous.QuadraticLowerBound
import Tridisk.Foundations.TorusCoefficientBound

/-!
# From a normalized four-variable estimate to the unrestricted tridisk bound

A nonzero tridisk quadratic is lifted by adding one coordinate. Its scalar norm
is unchanged and is positive, so the normalized four-variable bilinear
estimate applies without a limiting argument.
-/

namespace Tridisk

open scoped ENNReal

theorem polydiskNorm_ne_zero_of_polynomial_ne_zero {d : ℕ} {p : Polynomial d}
    (hp : p ≠ 0) : polydiskNorm p ≠ 0 := by
  intro hz
  apply hp
  ext m
  have h := coefficient_norm_le_torusNorm p m
  rw [← polydiskNorm_eq_torusNorm, hz,
    ← ENNReal.ofReal_zero, ENNReal.ofReal_le_ofReal_iff le_rfl] at h
  simpa [norm_le_zero_iff] using h

/-- The normalized bilinear estimate needed from the disk-map argument. -/
def FourVariableDiskBound (C : ℝ) : Prop :=
  ∀ (A : Fin 4 → Fin 4 → ℂ), (∀ i j, A i j = A j i) →
    ∀ u v : Fin 4 → ℂ, (∀ i, ‖u i‖^2 + ‖v i‖^2 ≤ 2) →
      (∀ z : Fin 4 → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        ‖∑ i, ∑ j, A i j * (z i * z j)‖ ≤ 1) →
      ‖∑ i, ∑ j, A i j * (u i * v j)‖ ≤ C

theorem quadratic_schurAgler_le_of_fourVariableDiskBound {C : ℝ} (hC : 0 ≤ C)
    (hDisk : FourVariableDiskBound C) (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    schurAglerNorm p ≤ ENNReal.ofReal C * polydiskNorm p := by
  by_cases hzero : p = 0
  · subst p
    have h := schurAglerNorm_le_coefficientSum (0 : Polynomial 3)
    simp only [MvPolynomial.support_zero, Finset.sum_empty, ENNReal.ofReal_zero] at h
    exact h.trans (zero_le _)
  have hTop : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  let S := (polydiskNorm p).toReal
  have hS : 0 < S := ENNReal.toReal_pos (polydiskNorm_ne_zero_of_polynomial_ne_zero hzero) hTop
  have hSbound : ENNReal.ofReal S = polydiskNorm p := ENNReal.ofReal_toReal hTop
  obtain ⟨A, hA, hLift⟩ := exists_symmetric_homogeneousLift p hp
  have hSymm (i j : Fin 4) : A i j = A j i := by
    exact (congrFun (congrFun hA.eq i) j).symm
  obtain ⟨u, v, huv, hObj⟩ := exists_bilinear_quadratic_optimum (by norm_num) A hSymm
  let D (i j : Fin 4) := ((S : ℝ) : ℂ)⁻¹ * A i j
  have hD (i j : Fin 4) : D i j = D j i := congrArg (fun m : ℂ => ((S : ℝ) : ℂ)⁻¹ * m) (hSymm i j)
  have hscale (x y : Fin 4 → ℂ) :
      ‖∑ i, ∑ j, D i j * (x i * y j)‖ = ‖∑ i, ∑ j, A i j * (x i * y j)‖ / S := by
    simp only [D, mul_assoc, ← Finset.mul_sum, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hS]
    ring
  have hs (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
      ‖∑ i, ∑ j, D i j * (z i * z j)‖ ≤ 1 := by
    rw [hscale, div_le_iff₀ hS, one_mul, ← eval_quadraticPolynomial, hLift]
    change ‖MvPolynomial.eval z (homogeneousLift p)‖ ≤ (polydiskNorm p).toReal
    apply (ENNReal.ofReal_le_iff_le_toReal hTop).mp
    rw [← polydiskNorm_homogeneousLift p hp]
    exact le_iSup (fun w : ClosedPolydisk 4 =>
      ENNReal.ofReal ‖MvPolynomial.eval w.val (homogeneousLift p)‖) ⟨z, hz⟩
  have hB := hDisk D hD u v huv hs
  rw [hscale, div_le_iff₀ hS] at hB
  apply (schurAglerNorm_le_homogeneousLift p).trans
  rw [← hLift, hObj, ← hSbound, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hB

theorem quadraticConstant_le_of_fourVariableDiskBound {C : ℝ} (hC : 0 ≤ C)
    (hDisk : FourVariableDiskBound C) : quadraticConstant ≤ ENNReal.ofReal C := by
  apply sSup_le
  rintro _ ⟨p, hp0, hp, rfl⟩
  have hTop : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  apply (ENNReal.div_le_iff_le_mul (Or.inl (polydiskNorm_ne_zero_of_polynomial_ne_zero hp0))
    (Or.inl hTop)).mpr
  exact quadratic_schurAgler_le_of_fourVariableDiskBound hC hDisk p hp

theorem unrestrictedBounds_of_fourVariableDiskBound
    (hDisk : FourVariableDiskBound upperBound) :
    ENNReal.ofReal gamma ≤ quadraticConstant ∧ quadraticConstant ≤ ENNReal.ofReal upperBound :=
  ⟨gamma_le_quadraticConstant, quadraticConstant_le_of_fourVariableDiskBound
    (gamma_pos.le.trans gamma_lt_upperBound.le) hDisk⟩

end Tridisk
