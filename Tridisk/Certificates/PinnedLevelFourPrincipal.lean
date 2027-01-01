import Tridisk.Certificates.PinnedLevelFourArithmetic

/-! Exact positivity on the 27-dimensional principal part of the level-four residual. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem principal_residual_psd : (realMatrix principalResidual).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier7 _ factor7
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact fun i j => symmetricTable_symm _ (principal i) (principal j)
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 27,
        fastDominantRow factorScale factorMultiplier7 principalResidual factor7 j = true := by
      apply cases27
      all_goals decide +kernel
    exact rows i

end Tridisk.Certificates.PinnedLevelFour
