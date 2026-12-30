import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.FiniteMoments.PinnedCoordinateChanges

/-! Scalar multiplication and independent unimodular changes preserve
a pinned ratio. The scalar factors are retained explicitly so the
statement is usable before dividing. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal

theorem pinnedNorm_smul (N : ℕ) {d : ℕ} (a : ℂ) (p : Polynomial d) :
    pinnedNorm N (a • p) = ENNReal.ofReal ‖a‖ * pinnedNorm N p := by
  apply le_antisymm
  · obtain ⟨G,hG,h⟩ := pinnedNorm_attains N (a • p)
    rw [h,pinnedMomentVector_smul,norm_smul,ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_left' (pinnedMoment_le_pinnedNorm hG p) _
  · obtain ⟨G,hG,h⟩ := pinnedNorm_attains N p
    rw [h,← ENNReal.ofReal_mul (norm_nonneg _),← norm_smul,← pinnedMomentVector_smul]
    exact pinnedMoment_le_pinnedNorm hG (a • p)

theorem polydiskNorm_smul {d : ℕ} (a : ℂ) (p : Polynomial d) :
    polydiskNorm (a • p) = ENNReal.ofReal ‖a‖ * polydiskNorm p := by
  unfold polydiskNorm
  rw [ENNReal.mul_iSup]
  congr 1
  funext z
  have h : eval z.val (a • p) = a • eval z.val p := (MvPolynomial.aeval z.val).toLinearMap.map_smul a p
  rw [h,norm_smul,ENNReal.ofReal_mul (norm_nonneg _)]

theorem pinned_gauge_equivalence (N : ℕ) {d : ℕ} (p : Polynomial d)
    (u : Fin d → ℂ) (hu : ∀ i, ‖u i‖ = 1) (t : ℂ) (ht : t ≠ 0) {γ : ℝ≥0∞} :
    pinnedNorm N (t • coordinateScale u p) < γ * polydiskNorm (t • coordinateScale u p) ↔
      pinnedNorm N p < γ * polydiskNorm p := by
  rw [pinnedNorm_smul,polydiskNorm_smul,pinnedNorm_coordinateRotation N p u hu,
    polydiskNorm_coordinateRotation p u hu, ← mul_assoc, mul_comm γ _, mul_assoc]
  exact ENNReal.mul_lt_mul_left
    (ENNReal.ofReal_ne_zero_iff.mpr (norm_pos_iff.mpr ht)) ENNReal.ofReal_ne_top

end Tridisk.ContactGeometry
