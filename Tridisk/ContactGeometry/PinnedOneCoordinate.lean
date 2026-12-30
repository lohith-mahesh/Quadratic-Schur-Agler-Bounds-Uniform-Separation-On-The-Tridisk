import Tridisk.ContactGeometry.PinnedCoordinateExtension
import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.Foundations.DiskInequality
import Tridisk.Foundations.TorusMaximum
import Mathlib.Tactic

/-! Each partial coordinate shift admits a contractive extension by zero.
This makes the one-variable von Neumann inequality available for its first
two powers, without asserting that the extended tuple commutes. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal ComplexOrder InnerProductSpace

variable {d N : ℕ} {G : Gram d N}

noncomputable def coordinateDiskQuadratic (i : Fin d) (a b c : ℂ) : Polynomial d :=
  C a + C b * X i + C c * X i ^ 2

@[simp] theorem eval_coordinateDiskQuadratic (i : Fin d) (a b c : ℂ) (z : Fin d → ℂ) :
    eval z (coordinateDiskQuadratic i a b c) = a + b*z i + c*(z i)^2 := by
  simp [coordinateDiskQuadratic]

theorem coordinateDiskQuadratic_degree_le (i : Fin d) (a b c : ℂ) :
    (coordinateDiskQuadratic i a b c).totalDegree ≤ 2 := by
  unfold coordinateDiskQuadratic
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by
      simp only [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by simp))

theorem coordinateDiskQuadratic_scalar_le_one (i : Fin d) (a b c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a + b*z + c*z^2‖ ≤ 1) :
    polydiskNorm (coordinateDiskQuadratic i a b c) ≤ 1 := by
  rw [polydiskNorm_eq_torusNorm]
  apply iSup_le
  intro z
  change ENNReal.ofReal ‖eval z.val (coordinateDiskQuadratic i a b c)‖ ≤ 1
  rw [eval_coordinateDiskQuadratic, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (h _ (z.property i))

/-- The norm of the retained moment of a disk-contractive one-coordinate
quadratic is at most one, for every pinned Gram and cutoff at least two. -/
theorem pinnedMoment_coordinateDiskQuadratic_le_one (hG : IsPinnedGram G)
    (hN : 2 ≤ N) (i : Fin d) (a b c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a + b*z + c*z^2‖ ≤ 1) :
    ‖pinnedMomentVector hG (coordinateDiskQuadratic i a b c)‖ ≤ 1 := by
  let S := extendedShift hG i (show 1 ≤ N by omega)
  let T : ContractionTuple 1 (GramHilbert hG.posSemidef) :=
    ⟨fun _ => S, fun _ => extendedShift_norm_le hG i (by omega), fun _ _ => Commute.refl _⟩
  let p := coordinateDiskQuadratic (0 : Fin 1) a b c
  let u := pinnedUnit hG
  have hr {e : ℕ} (j : Fin e) : coordinateDiskQuadratic j a b c = C a + b • X j + c • (X j)^2 := by
    simp [coordinateDiskQuadratic, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hC : evaluationHom T (C a) = a • (1 : Operator (GramHilbert hG.posSemidef)) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  have hCM : polynomialMomentLinear hG.posSemidef (C a)=a • u :=
    pinnedMomentVector_C hG a
  have hEq : evaluate p T u = pinnedMomentVector hG (coordinateDiskQuadratic i a b c) := by
    change evaluate (coordinateDiskQuadratic (0 : Fin 1) a b c) T u =
      polynomialMomentLinear hG.posSemidef (coordinateDiskQuadratic i a b c)
    rw [hr, hr, ← evaluationHom_eq_evaluate]
    conv_rhs =>
      rw [map_add, map_add, map_smul, map_smul, hCM,
        pinnedMoment_X hG i (by omega), pinnedMoment_X_sq hG i hN]
    simp only [map_add, map_smul, map_pow, map_mul, hC, evaluationHom_X, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, pow_two,
      ContinuousLinearMap.mul_apply]
    change a • u + b • S u + c • S (S u) = _
    simp only [S, u, extendedShift_unit hG i (by omega), extendedShift_basis hG i hN]
  rw [← hEq]
  have hT := evaluate_le_polydiskNorm_disk p T
  have hval : ‖evaluate p T‖ ≤ 1 := hT.trans (by
    have hh := coordinateDiskQuadratic_scalar_le_one (0 : Fin 1) a b c h
    simpa [p] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) hh)
  exact ((evaluate p T).le_opNorm u).trans (by simpa [u] using hval)

end Tridisk.ContactGeometry
