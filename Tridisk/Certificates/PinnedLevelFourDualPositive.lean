import Tridisk.Certificates.PinnedLevelFourArithmetic

/-! Exact positivity of the three level-four dual blocks. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem upper_block_0_psd : (realMatrix block0).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier4 _ factor4
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact symmetricTable_symm _
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 20,
        fastDominantRow factorScale factorMultiplier4 block0 factor4 j = true := by
      apply cases20
      all_goals decide +kernel
    exact rows i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem upper_block_1_psd : (realMatrix block1).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier5 _ factor5
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact symmetricTable_symm _
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 20,
        fastDominantRow factorScale factorMultiplier5 block1 factor5 j = true := by
      apply cases20
      all_goals decide +kernel
    exact rows i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem upper_block_2_psd : (realMatrix block2).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier6 _ factor6
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact symmetricTable_symm _
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 20,
        fastDominantRow factorScale factorMultiplier6 block2 factor6 j = true := by
      apply cases20
      all_goals decide +kernel
    exact rows i

end Tridisk.Certificates.PinnedLevelFour
