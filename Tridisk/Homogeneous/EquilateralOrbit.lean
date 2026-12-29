import Tridisk.Foundations.CoordinateChanges
import Tridisk.Homogeneous.EquilateralUpper
import Mathlib.Data.ENNReal.Inv

/-! Every nonzero rescaling and independent rotation of the equilateral
witness has the same sharp ratio. This proves the sufficiency of the
stated equality orbit, not the universal bound or uniqueness. -/

namespace Tridisk

open scoped ENNReal

theorem polydiskNorm_const_mul {d : ℕ} (a : ℂ) (p : Polynomial d) :
    polydiskNorm (MvPolynomial.C a * p) = ENNReal.ofReal ‖a‖ * polydiskNorm p := by
  rw [polydiskNorm, polydiskNorm, ENNReal.mul_iSup]
  simp only [map_mul, MvPolynomial.eval_C, Complex.norm_mul,
    ENNReal.ofReal_mul (norm_nonneg a)]

private theorem norm_evaluate_const_mul {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : ContractionTuple d E) (a : ℂ) (p : Polynomial d) :
    ‖evaluate (MvPolynomial.C a * p) T‖ = ‖a‖ * ‖evaluate p T‖ := by
  simp only [← evaluationHom_eq_evaluate, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  exact norm_smul a (evaluationHom T p)

theorem schurAglerNorm_const_mul {d : ℕ} (a : ℂ) (p : Polynomial d) :
    schurAglerNorm (MvPolynomial.C a * p) = ENNReal.ofReal ‖a‖ * schurAglerNorm p := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨E, g, h, hc, T, rfl⟩
    letI := g
    letI := h
    letI := hc
    rw [norm_evaluate_const_mul, ENNReal.ofReal_mul (norm_nonneg a)]
    exact mul_le_mul_left' (evaluation_le_schurAglerNorm p T) _
  · conv_lhs => unfold schurAglerNorm; rw [ENNReal.mul_sSup]
    refine iSup_le fun b => iSup_le ?_
    rintro ⟨E, g, h, hc, T, rfl⟩
    letI := g
    letI := h
    letI := hc
    rw [← ENNReal.ofReal_mul (norm_nonneg a), ← norm_evaluate_const_mul]
    exact evaluation_le_schurAglerNorm _ T

/-- Orbit sufficiency in the equality statement of the homogeneous theorem. -/
theorem equilateralOrbit_polydiskRatio (a : ℂ) (ha : a ≠ 0) (r : Fin 3 → ℂ)
    (hr : ∀ i, ‖r i‖ = 1) :
    let p := MvPolynomial.C a * coordinateScale r equilateralPolynomial
    schurAglerNorm p / polydiskNorm p = ENNReal.ofReal gamma := by
  dsimp
  rw [schurAglerNorm_const_mul, polydiskNorm_const_mul, schurAglerNorm_coordinateRotation _ _ hr,
    polydiskNorm_coordinateRotation _ _ hr, ENNReal.mul_div_mul_left _ _
      (ne_of_gt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ha))) ENNReal.ofReal_ne_top]
  exact equilateralPolynomial_polydiskRatio

end Tridisk
