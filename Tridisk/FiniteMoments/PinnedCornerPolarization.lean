import Tridisk.Foundations.QuadraticVariational

/-!
# Polarization of partial quadratic corners

The middle Hilbert space only needs to contain the first images and the
adjoints of the second shifts. No common commuting extension of the partial
shifts is required.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal InnerProduct InnerProductSpace

variable {d : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem inner_sum_le_quadratic_schurAglerNorm
    (A : Fin d → Fin d → ℂ) (u v : Fin d → E)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsymm : ∀ i j, ⟪u i, v j⟫_ℂ = ⟪u j, v i⟫_ℂ) :
    ENNReal.ofReal ‖∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℂ‖ ≤
      schurAglerNorm (quadraticPolynomial A) := by
  obtain ⟨n, _, X, Y, hX, hY, hXY⟩ := exists_bilinear_coordinates u v
  let Z (i : Fin d) := polarizedColumn (X i) (Y i)
  have hZ : ∀ i, ∑ k, ‖Z i k‖ ^ 2 ≤ 1 := by
    intro i
    apply polarizedColumn_subunit
    · rw [hX]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
    · rw [hY]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
  have he (i j : Fin d) : (∑ k, Z i k * Z j k) = ⟪u i, v j⟫_ℂ := by
    simp only [Z, polarizedColumn_bilinear]
    simp_rw [mul_comm (Y i _)]
    rw [hXY, hXY, ← hsymm i j]
    ring
  simpa only [quadraticPairing, he] using quadraticPairing_le_schurAglerNorm A Z hZ

/-- For symmetric second moments, the norm of the output vector is bounded by
the Schur–Agler norm of the homogeneous quadratic formed from those moments. -/
theorem partial_corner_le_quadratic_schurAglerNorm [CompleteSpace E] [CompleteSpace F]
    (A : Fin d → Fin d → ℂ) (S : Fin d → E →L[ℂ] F) (x : Fin d → E)
    (hS : ∀ i, ‖S i‖ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (hsymm : ∀ i j, S i (x j) = S j (x i)) :
    ENNReal.ofReal ‖∑ i, ∑ j, A i j • S i (x j)‖ ≤
      schurAglerNorm (quadraticPolynomial A) := by
  let w : F := ∑ i, ∑ j, A i j • S i (x j)
  change ENNReal.ofReal ‖w‖ ≤ _
  by_cases hw : w = 0
  · simp [hw]
  let y : F := (‖w‖⁻¹ : ℂ) • w
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, Complex.norm_real, abs_of_nonneg hwn.le, hwn.ne']
  have hyw : ⟪y, w⟫_ℂ = ‖w‖ := by
    simp only [y, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    field_simp [hwn.ne']
    ring
  have hbound := inner_sum_le_quadratic_schurAglerNorm A
    (fun i => ((S i)†) y) x
    (fun i => by
      have h := ((S i)†).le_opNorm y
      rw [ContinuousLinearMap.adjoint.norm_map, hy, mul_one] at h
      exact h.trans (hS i)) hx
    (fun i j => by simp only [ContinuousLinearMap.adjoint_inner_left, hsymm i j])
  simp only [ContinuousLinearMap.adjoint_inner_left] at hbound
  have hwinner : (∑ i, ∑ j, A i j * ⟪y, S i (x j)⟫_ℂ) = ⟪y, w⟫_ℂ := by
    simp only [w, inner_sum, inner_smul_right]
  rw [hwinner, hyw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwn.le] at hbound
  exact hbound

end Tridisk.FiniteMoments
