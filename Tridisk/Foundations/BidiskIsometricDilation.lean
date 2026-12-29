import Tridisk.Foundations.BidiskDilation
import Tridisk.Foundations.DilationCompression

/-! The two Hardy lifts from the joint defect unitary are a commuting
isometric dilation with contractive first-coordinate compression. -/

namespace Tridisk

open BidiskDefectData

theorem exists_bidisk_isometric_dilation {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : ContractionTuple 2 E) :
    ∃ (V : ContractionTuple 2 (HilbertTail E))
      (P : HilbertTail E →L[ℂ] E) (J : E →L[ℂ] HilbertTail E),
      (∀ i, Isometry (V.operator i)) ∧ Function.LeftInverse P J ∧
      ‖P‖ ≤ 1 ∧ ‖J‖ ≤ 1 ∧ ∀ i x, P (V.operator i x) = T.operator i (P x) := by
  obtain ⟨D⟩ := nonempty_bidisk_defectData (T.operator 0) (T.operator 1)
    (T.contractive 0) (T.contractive 1) (T.commutes 0 1)
  let A := D.hardyLeft.toContinuousLinearMap
  let B := D.hardyRight.toContinuousLinearMap
  let V : ContractionTuple 2 (HilbertTail E) := {
    operator := ![A, B]
    contractive := by
      intro i
      fin_cases i
      · exact D.hardyLeft.norm_toContinuousLinearMap_le
      · exact D.hardyRight.norm_toContinuousLinearMap_le
    commutes := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact Commute.refl A
      · exact D.hardy_lifts_commute (T.commutes 0 1)
      · exact (D.hardy_lifts_commute (T.commutes 0 1)).symm
      · exact Commute.refl B }
  refine ⟨V, hilbertFirst, hilbertFirstInclusion, ?_, hilbertFirst_leftInverse,
    hilbertFirst_norm_le_one, hilbertFirstInclusion_norm_le_one, ?_⟩
  · intro i
    fin_cases i
    · exact D.hardyLeft.isometry
    · exact D.hardyRight.isometry
  · intro i x
    fin_cases i
    · exact D.hardyLeft_fst x
    · exact D.hardyRight_fst x

end Tridisk
