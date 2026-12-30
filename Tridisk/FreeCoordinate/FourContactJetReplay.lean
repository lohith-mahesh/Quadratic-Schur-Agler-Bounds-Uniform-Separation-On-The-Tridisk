import Tridisk.Certificates.FiniteModularRank
import Tridisk.FreeCoordinate.FourContactJetEntryReplay
import Tridisk.FreeCoordinate.FourContactCompactInverse
import Tridisk.FreeCoordinate.FourContactBlockedEquationReplay

/-! Exact jet values and stationarity are replayed independently of the modular
rank certificate. Only the small congruence passes to the determinant lemma. -/

namespace Tridisk.FreeCoordinate.FourContact


theorem exactJetMatrix_int_det_ne_zero : exactJetMatrix.det ≠ 0 :=
  Certificates.finite103_rank_transfer exactJetMatrix modularInverse
    ((congrArg (fun m => m * modularInverse) jet_matrix_modular).trans modular_rank_witness)

theorem exactJetMatrix_mulVec_injective :
    Function.Injective (exactJetMatrix.map (Int.castRingHom ℝ)).mulVec :=
  Certificates.integer_matrix_mulVec_injective (K := ℝ) exactJetMatrix exactJetMatrix_int_det_ne_zero

end Tridisk.FreeCoordinate.FourContact
