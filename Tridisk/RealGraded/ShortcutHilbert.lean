import Tridisk.RealGraded.ShortcutCorner
import Tridisk.Foundations.CornerCoordinates

/-! # Pinned shortcut corners on arbitrary Hilbert spaces

Only the two successive vector families need finite coordinates. The
contraction test is applied on the original Hilbert space.
-/

namespace Tridisk.RealGraded

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem shortcutHilbert_slack (T : Operator E) (hT : ‖T‖ ≤ 1)
    (x y u v : E) (b : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxv : ⟪x, v⟫_ℂ = 0) (huy : ⟪u, y⟫_ℂ = 0)
    (hTx : T x = u + b • y) (hTv : T v = ((‖v‖ ^ 2 : ℝ) : ℂ) • y) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2)/2 ≤ 1 ∧ ‖b‖ ≤ 1 - (‖u‖ ^ 2 + ‖v‖ ^ 2)/2 := by
  let U := ‖u‖ ^ 2
  let V := ‖v‖ ^ 2
  have htest (a t : ℂ) :
      ‖b * a + t * (V : ℂ)‖ ^ 2 + U * ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖t‖ ^ 2 * V := by
    have hform : T (a • x + t • v) = a • u + (b * a + t * (V : ℂ)) • y := by
      rw [map_add, map_smul, map_smul, hTx, hTv, smul_add, smul_smul, add_assoc,
        smul_smul, ← add_smul, mul_comm a b]
    have hbdd := T.le_of_opNorm_le hT (a • x + t • v)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hbdd 2
    have horth1 : ⟪a • u, (b*a + t * (V : ℂ)) • y⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, huy, mul_zero, mul_zero]
    have horth2 : ⟪a • x, t • v⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, hxv, mul_zero, mul_zero]
    rw [hform, one_mul, pow_two, pow_two,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2] at hh
    simpa [U, V, norm_smul, hx, hy, pow_two, mul_assoc, mul_left_comm, mul_comm, add_comm] using hh
  obtain ⟨hU, hV, hd⟩ := shortcutDefect_of_test U V b (sq_nonneg _) htest
  have he : (U + V) / 2 ≤ 1 := by linarith
  exact ⟨he, (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr he)).mp (by
    nlinarith only [hd, sq_nonneg (U - V)])⟩

/-- Proposition 6.3 without a finite-dimensional restriction on the middle
grade. The shape assumption gives exactly the two successive blocks and
the direct endpoint shortcut; all other blocks vanish. -/
theorem shortcutCorner_hilbert_bound (T : ContractionTuple 3 E)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    (u v : Fin 3 → E) (b : Fin 3 → ℂ)
    (hxu : ∀ i, ⟪x, u i⟫_ℂ = 0) (hyu : ∀ i, ⟪y, u i⟫_ℂ = 0)
    (hxv : ∀ i, ⟪x, v i⟫_ℂ = 0) (hyv : ∀ i, ⟪y, v i⟫_ℂ = 0)
    (hshape : ∀ i ξ, T.operator i ξ =
      ⟪x, ξ⟫_ℂ • u i + (b i * ⟪x, ξ⟫_ℂ + ⟪v i, ξ⟫_ℂ) • y)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ‖⟪y, evaluate p T x⟫_ℂ‖ ≤ gamma * (polydiskNorm p).toReal := by
  classical
  have hexx : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  have heyy : ⟪y, y⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hy]
  have hTx (i : Fin 3) : T.operator i x = u i + b i • y := by
    rw [hshape, hexx, inner_eq_zero_symm.mp (hxv i)]
    simp
  have hTy (i : Fin 3) : T.operator i y = 0 := by
    rw [hshape, hxy, inner_eq_zero_symm.mp (hyv i)]
    simp
  have hTv (i : Fin 3) : T.operator i (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) • y := by
    rw [hshape, hxv i]
    simp [inner_self_eq_norm_sq_to_K]
  have h1 (i : Fin 3) : ⟪y, T.operator i x⟫_ℂ = b i := by
    rw [hTx, inner_add_right, hyu i, inner_smul_right, heyy, mul_one, zero_add]
  have h2 (i j : Fin 3) : ⟪y, (T.operator i * T.operator j) x⟫_ℂ = ⟪v i, u j⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply, hTx, map_add, map_smul, hTy, smul_zero, add_zero,
      hshape, hxu j, zero_smul, mul_zero, zero_add, zero_add, inner_smul_right, heyy, mul_one]
  have hsym (i j : Fin 3) : ⟪v i, u j⟫_ℂ = ⟪v j, u i⟫_ℂ := by
    rw [← h2, ← h2, T.commutes i j]
  obtain ⟨n, hn, Y, X, hY, hX, hYX⟩ := exists_bilinear_coordinates v u
  have hs (i : Fin 3) :
      let s := ((∑ k, ‖X i k‖ ^ 2) + (∑ k, ‖Y i k‖ ^ 2))/2
      s ≤ 1 ∧ ‖b i‖ ≤ 1 - s := by
    dsimp only
    rw [hX i, hY i]
    exact shortcutHilbert_slack _ (T.contractive i) x y (u i) (v i) (b i) hx hy (hxv i)
      (inner_eq_zero_symm.mp (hyu i)) (hTx i) (hTv i)
  have hxy' : ⟪y, x⟫_ℂ = 0 := inner_eq_zero_symm.mp hxy
  obtain ⟨c, l, A, hA, rfl⟩ := mixedQuadratic_surjective p hp
  have hmoment := shortcutMoment_bound_of_slack X Y b hs (fun i j => by
    rw [hYX i j, hYX j i, hsym i j]) c l A hA
  simp_rw [hYX] at hmoment
  rw [← evaluationHom_eq_evaluate]
  simp only [mixedQuadratic, map_add, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, map_smul, map_one, evaluationHom_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_quadraticPolynomial, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply, inner_add_right, inner_sum,
    inner_smul_right, h1, h2, hxy', mul_zero, zero_add]
  simpa only [mixedQuadratic, ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] using hmoment

end Tridisk.RealGraded
