import Tridisk.RealGraded.Evaluation
import Tridisk.Homogeneous.EquilateralGram
import Tridisk.Homogeneous.EquilateralPolynomial
import Tridisk.Foundations.TorusMaximum

/-!
# Scalar sharpness of the real graded bound

The equilateral real unit vectors give the sharp ratio in the one-by-one
matrix-valued case. The second grade's corner is the equilateral Gram
pairing; the scalar denominator attains its exact value on the torus.
-/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ENNReal
open Matrix

theorem equilateralVector_unit (i : Fin 3) : ∑ k, equilateralVector i k ^ 2 = 1 := by
  have h : equilateralGram i i = 1 := by simp [equilateralGram_entry]
  simpa only [equilateralGram, pow_two] using h

/-- The complexification of the equilateral real middle vectors. -/
noncomputable def equilateralRealColumns (i : Fin 3) (k : Fin 2) : ℂ :=
  equilateralVector i k

private theorem equilateralRealColumns_mul (i j : Fin 3) :
    (∑ k, equilateralRealColumns i k * equilateralRealColumns j k) =
      (equilateralGram i j : ℂ) := by
  simp [equilateralRealColumns, equilateralGram]

private theorem equilateralRealColumns_symm (i j : Fin 3) :
    (∑ k, equilateralRealColumns i k * equilateralRealColumns j k) =
      (∑ k, equilateralRealColumns j k * equilateralRealColumns i k) := by
  simp only [mul_comm (equilateralRealColumns i _)]

theorem equilateral_gradedEval_corner :
    gradedEval (fun (_ _ : Unit) => equilateralPolynomial)
      equilateralRealColumns equilateralRealColumns ((), top) ((), bottom) =
      equilateralPair (alpha : ℂ) (-1) := by
  rw [gradedEval_eq_gradedHom _ _ _ equilateralRealColumns_symm,
    equilateralPolynomial, map_quadraticPolynomial]
  simp only [gradedHom_X, gradedBlock_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, cornerBlock, equilateralRealColumns_mul, equilateralPair, symmetricCoefficients]

private theorem entry_norm_le_operatorNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1 : ℂ)
  let y := (EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)
  have hy : y i = A i j := by
    change (A *ᵥ (Pi.single j (1 : ℂ))) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hx : ‖x‖ = 1 := by simp [x]
  rw [← hy]
  exact (PiLp.norm_apply_le y i).trans
    (by simpa only [hx, mul_one] using A.l2_opNorm_mulVec x)

theorem equilateral_gradedEval_lower :
    3 * (alpha + 1) ≤ ‖gradedEval (fun (_ _ : Unit) => equilateralPolynomial)
      equilateralRealColumns equilateralRealColumns‖ := by
  rw [← equilateralPair_pos alpha (by linarith only [alpha_bounds.1]),
    ← equilateral_gradedEval_corner]
  exact entry_norm_le_operatorNorm _ _ _

private theorem scalarEval_unit_norm (p : Polynomial 3) (z : Fin 3 → ℂ) :
    ‖scalarEval (fun (_ _ : Unit) => p) z‖ = ‖MvPolynomial.eval z p‖ := by
  have he : scalarEval (fun (_ _ : Unit) => p) z =
      (MvPolynomial.eval z p) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    simp [scalarEval]
  rw [he, norm_smul, norm_one, mul_one]

theorem equilateral_scalarEval_max :
    IsGreatest {r : ℝ | ∃ z ∈ Torus 3,
      r = ‖scalarEval (fun (_ _ : Unit) => equilateralPolynomial) z‖}
      (3 * (alpha + 1) / gamma) := by
  obtain ⟨z, hz⟩ := exists_torus_norming_point equilateralPolynomial
  have hpos : 0 < 3 * (alpha + 1) / gamma :=
    div_pos (by linarith only [alpha_bounds.1]) gamma_pos
  have he : ‖MvPolynomial.eval z.val equilateralPolynomial‖ = 3 * (alpha + 1) / gamma := by
    rw [equilateralPolynomial_torusNorm, ENNReal.ofReal_eq_ofReal_iff hpos.le (norm_nonneg _)] at hz
    exact hz.symm
  refine ⟨⟨z.val, z.property, by rw [scalarEval_unit_norm, he]⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [scalarEval_unit_norm, ← ENNReal.ofReal_le_ofReal_iff hpos.le,
    ← equilateralPolynomial_torusNorm]
  exact le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval w.val equilateralPolynomial‖)
    ⟨w, hw⟩

/-- A bound valid for the admissible scalar test must be at least γ. -/
theorem gamma_le_of_equilateral_graded_bound {C : ℝ}
    (h : ‖gradedEval (fun (_ _ : Unit) => equilateralPolynomial)
      equilateralRealColumns equilateralRealColumns‖ ≤ C * (3 * (alpha + 1) / gamma)) :
    gamma ≤ C := by
  have hpos : 0 < 3 * (alpha + 1) / gamma :=
    div_pos (by linarith only [alpha_bounds.1]) gamma_pos
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = 3 * (alpha + 1) := by field_simp [gamma_pos.ne']
    _ ≤ _ := equilateral_gradedEval_lower.trans h

end Tridisk.RealGraded
