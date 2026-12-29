import Tridisk.Foundations.QuadraticPolynomial
import Tridisk.Foundations.VaropoulosFinite
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Finite subunit columns give realizable quadratic operator pairings. -/

namespace Tridisk

open scoped ENNReal

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- Assemble the commuting contractions associated with a family of subunit columns. -/
noncomputable def varopoulosTuple (u : Fin d → ι → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) : ContractionTuple d (ThreeGradeSpace ι) where
  operator i := varopoulosFinite (u i)
  contractive i := varopoulosFinite_norm_le_one (u i) (hu i)
  commutes i j := varopoulosFinite_commute (u i) (u j)

/-- Bilinear, rather than Hermitian, pairing of the columns with the coefficient matrix. -/
noncomputable def quadraticPairing (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * (∑ k, u i k * u j k)

/-- Unit rank-one operator from the input endpoint to the output endpoint. -/
noncomputable def threeGradeCorner : Operator (ThreeGradeSpace ι) := by
  classical
  exact (EuclideanSpace.proj (none : Option (Option ι))).smulRight
    (EuclideanSpace.single (some none) 1)

private theorem norm_input_projection :
    ‖(EuclideanSpace.proj (𝕜 := ℂ) (none : Option (Option ι)))‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x none‖ ≤ 1 * ‖x‖
    simpa using PiLp.norm_apply_le x none
  · classical
    let x : ThreeGradeSpace ι := EuclideanSpace.single none 1
    have h := (EuclideanSpace.proj (𝕜 := ℂ) (none : Option (Option ι))).le_opNorm x
    change ‖x none‖ ≤ _ at h
    simpa [x] using h

@[simp] theorem norm_threeGradeCorner : ‖(threeGradeCorner : Operator (ThreeGradeSpace ι))‖ = 1 := by
  unfold threeGradeCorner
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_input_projection]
  simp

theorem varopoulosFinite_mul_eq_smul_corner (u v : ι → ℂ) :
    varopoulosFinite u * varopoulosFinite v = (∑ k, u k * v k) • threeGradeCorner := by
  classical
  ext1 x
  ext1 i
  rcases i with _ | (_ | i) <;>
    simp [threeGradeCorner, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul,
      mul_comm]

/-- Evaluation on the column tuple is a scalar times the unit endpoint corner. -/
theorem evaluate_quadraticPolynomial_varopoulosTuple
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    evaluate (quadraticPolynomial A) (varopoulosTuple u hu) =
      quadraticPairing A u • threeGradeCorner := by
  rw [evaluate_quadraticPolynomial]
  simp only [varopoulosTuple, varopoulosFinite_mul_eq_smul_corner, smul_smul, quadraticPairing]
  simp_rw [← Finset.sum_smul]

theorem norm_evaluate_quadraticPolynomial_varopoulosTuple
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    ‖evaluate (quadraticPolynomial A) (varopoulosTuple u hu)‖ = ‖quadraticPairing A u‖ := by
  rw [evaluate_quadraticPolynomial_varopoulosTuple,
    norm_smul (quadraticPairing A u) (threeGradeCorner : Operator (ThreeGradeSpace ι)),
    norm_threeGradeCorner, mul_one]

/-- The realization provides a lower bound, not the converse Gram reduction. -/
theorem quadraticPairing_le_schurAglerNorm
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    ENNReal.ofReal ‖quadraticPairing A u‖ ≤ schurAglerNorm (quadraticPolynomial A) := by
  rw [← norm_evaluate_quadraticPolynomial_varopoulosTuple A u hu]
  exact evaluation_le_schurAglerNorm _ _

end Tridisk
