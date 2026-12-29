import Tridisk.Foundations.EvaluationHom
import Tridisk.Foundations.TorusMaximum

/-! Coordinatewise rotations preserve both polynomial norms. Scaling a
coordinate by a subunit scalar can only decrease them. -/

namespace Tridisk

open scoped ENNReal

/-- Algebraic substitution of `r i * X i` for each variable. -/
noncomputable def coordinateScale {d : ℕ} (r : Fin d → ℂ) : Polynomial d →ₐ[ℂ] Polynomial d :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (r i) * MvPolynomial.X i)

@[simp] theorem coordinateScale_X {d : ℕ} (r : Fin d → ℂ) (i : Fin d) :
    coordinateScale r (MvPolynomial.X i) = MvPolynomial.C (r i) * MvPolynomial.X i :=
  MvPolynomial.aeval_X _ _

theorem coordinateScale_comp {d : ℕ} (r s : Fin d → ℂ) (p : Polynomial d) :
    coordinateScale r (coordinateScale s p) = coordinateScale (fun i => r i * s i) p := by
  have h : (coordinateScale r).comp (coordinateScale s) =
      coordinateScale (fun i => r i * s i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coordinateScale_X, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    rw [← mul_assoc, ← map_mul, mul_comm (s i), map_mul]
  exact congrArg (fun f : Polynomial d →ₐ[ℂ] Polynomial d => f p) h

theorem coordinateScale_one {d : ℕ} (p : Polynomial d) :
    coordinateScale (1 : Fin d → ℂ) p = p := by
  have h : coordinateScale (1 : Fin d → ℂ) = AlgHom.id ℂ (Polynomial d) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg (fun f : Polynomial d →ₐ[ℂ] Polynomial d => f p) h

theorem eval_coordinateScale {d : ℕ} (r z : Fin d → ℂ) (p : Polynomial d) :
    MvPolynomial.eval z (coordinateScale r p) = MvPolynomial.eval (fun i => r i * z i) p := by
  have h : (MvPolynomial.aeval z).comp (coordinateScale r) =
      MvPolynomial.aeval (fun i => r i * z i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coordinateScale_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    rfl
  exact congrArg (fun f : Polynomial d →ₐ[ℂ] ℂ => f p) h

/-- Scale the operators independently without losing pairwise commutation. -/
noncomputable def ContractionTuple.scaleCoordinates {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : ContractionTuple d E) (r : Fin d → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1) :
    ContractionTuple d E where
  operator i := r i • T.operator i
  contractive i := (norm_smul_le _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (T.contractive i)).trans (hr i)
  commutes i j := by
    change (r i • T.operator i) * (r j • T.operator j) =
      (r j • T.operator j) * (r i • T.operator i)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (r i), (T.commutes i j).eq]

theorem evaluate_coordinateScale {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContractionTuple d E) (r : Fin d → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1) (p : Polynomial d) :
    evaluate (coordinateScale r p) T = evaluate p (T.scaleCoordinates r hr) := by
  have h : (evaluationHom T).comp (coordinateScale r) =
      evaluationHom (T.scaleCoordinates r hr) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coordinateScale_X, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, evaluationHom_X, ContractionTuple.scaleCoordinates]
    rw [Algebra.smul_def]
  simpa only [evaluationHom_eq_evaluate, AlgHom.comp_apply] using
    congrArg (fun f : Polynomial d →ₐ[ℂ] Operator E => f p) h

theorem polydiskNorm_coordinateScale_le {d : ℕ} (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖ ≤ 1) : polydiskNorm (coordinateScale r p) ≤ polydiskNorm p := by
  refine iSup_le fun z => ?_
  rw [eval_coordinateScale]
  let w : ClosedPolydisk d := ⟨fun i => r i * z.val i, fun i => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (z.property i)).trans (hr i)⟩
  exact le_iSup (fun w : ClosedPolydisk d => ENNReal.ofReal ‖MvPolynomial.eval w.val p‖) w

theorem schurAglerNorm_coordinateScale_le {d : ℕ} (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖ ≤ 1) : schurAglerNorm (coordinateScale r p) ≤ schurAglerNorm p := by
  refine sSup_le ?_
  rintro _ ⟨E, g, h, hc, T, rfl⟩
  letI := g
  letI := h
  letI := hc
  rw [evaluate_coordinateScale T r hr]
  exact evaluation_le_schurAglerNorm p (T.scaleCoordinates r hr)

private theorem phase_inverse {d : ℕ} (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖ = 1) :
    coordinateScale (fun i => (r i)⁻¹) (coordinateScale r p) = p := by
  rw [coordinateScale_comp]
  have he : (fun i => (r i)⁻¹ * r i) = 1 := by
    funext i
    have h : r i ≠ 0 := norm_ne_zero_iff.mp (by rw [hr i]; exact one_ne_zero)
    exact inv_mul_cancel₀ h
  rw [he, coordinateScale_one]

/-- Each independent unimodular change of variables preserves the scalar norm. -/
theorem polydiskNorm_coordinateRotation {d : ℕ} (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖ = 1) : polydiskNorm (coordinateScale r p) = polydiskNorm p := by
  apply le_antisymm (polydiskNorm_coordinateScale_le p r fun i => (hr i).le)
  simpa only [phase_inverse p r hr] using
    polydiskNorm_coordinateScale_le (coordinateScale r p) (fun i => (r i)⁻¹)
      (fun i => by simp [norm_inv, hr i])

/-- Each independent unimodular change of variables preserves the operator norm. -/
theorem schurAglerNorm_coordinateRotation {d : ℕ} (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖ = 1) : schurAglerNorm (coordinateScale r p) = schurAglerNorm p := by
  apply le_antisymm (schurAglerNorm_coordinateScale_le p r fun i => (hr i).le)
  simpa only [phase_inverse p r hr] using
    schurAglerNorm_coordinateScale_le (coordinateScale r p) (fun i => (r i)⁻¹)
      (fun i => by simp [norm_inv, hr i])

end Tridisk
