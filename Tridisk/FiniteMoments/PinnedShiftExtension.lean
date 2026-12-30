import Tridisk.FiniteMoments.PinnedGrade
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Extend a pinned shift to the ambient Gram Hilbert space by projecting
onto its domain. The extensions commute on the constant vector at cutoff
two; no global commutation is claimed. -/

namespace Tridisk.FiniteMoments

variable {d N j : ℕ} {G : Gram d N}

noncomputable def pinnedExtendedShift (hG : IsPinnedGram G) (j : ℕ) (hj : j < N) (i : Fin d) :
    Operator (GramHilbert hG.posSemidef) := by
  letI : CompleteSpace (pinnedGrade hG j) := FiniteDimensional.complete ℂ _
  exact (pinnedGrade hG (j+1)).subtypeL.comp
    ((pinnedShift hG j hj i).comp (pinnedGrade hG j).orthogonalProjection)

theorem pinnedExtendedShift_norm_le (hG : IsPinnedGram G) (hj : j < N) (i : Fin d) :
    ‖pinnedExtendedShift hG j hj i‖ ≤ 1 := by
  letI : CompleteSpace (pinnedGrade hG j) := FiniteDimensional.complete ℂ _
  let P := (pinnedGrade hG j).orthogonalProjection
  let A := pinnedShift hG j hj i
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  change ‖A (P x)‖ ≤ 1 * ‖x‖
  have hP : ‖P‖ ≤ 1 := (pinnedGrade hG j).orthogonalProjection_norm_le
  have hA : ‖A‖ ≤ 1 := pinnedShift_norm_le hG hj i
  calc
    _ ≤ ‖A‖ * ‖P x‖ := A.le_opNorm _
    _ ≤ ‖P x‖ := by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg (P x))
    _ ≤ ‖P‖ * ‖x‖ := P.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (norm_nonneg x)

theorem pinnedExtendedShift_basis (hG : IsPinnedGram G) (hj : j < N)
    (i : Fin d) (a : DegreeBall d N) (ha : degree a.val ≤ j) :
    pinnedExtendedShift hG j hj i (pinnedBasis hG a) =
      pinnedBasis hG ⟨a.val + coordinate i, by simp; omega⟩ := by
  letI : CompleteSpace (pinnedGrade hG j) := FiniteDimensional.complete ℂ _
  let v : pinnedGrade hG j := ⟨pinnedBasis hG a, pinnedBasis_mem_grade hG a ha⟩
  change (pinnedShift hG j hj i ((pinnedGrade hG j).orthogonalProjection v)).val = _
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
  exact pinnedShift_basis hG hj i a ha

theorem pinnedExtendedShift_commutes_on_unit {H : Gram d 2}
    (hH : IsPinnedGram H) (i k : Fin d) :
    pinnedExtendedShift hH 1 (by decide) i (pinnedExtendedShift hH 1 (by decide) k (pinnedUnit hH)) =
      pinnedExtendedShift hH 1 (by decide) k (pinnedExtendedShift hH 1 (by decide) i (pinnedUnit hH)) := by
  unfold pinnedUnit
  rw [pinnedExtendedShift_basis hH (by decide) k _ (by simp [constantIndex]),
      pinnedExtendedShift_basis hH (by decide) i (constantIndex d 2) (by simp [constantIndex])]
  rw [pinnedExtendedShift_basis hH (by decide) i _ (by simp [constantIndex]),
      pinnedExtendedShift_basis hH (by decide) k _ (by simp [constantIndex])]
  apply congrArg (pinnedBasis hH)
  apply Subtype.ext
  simp [add_comm, constantIndex]

end Tridisk.FiniteMoments
