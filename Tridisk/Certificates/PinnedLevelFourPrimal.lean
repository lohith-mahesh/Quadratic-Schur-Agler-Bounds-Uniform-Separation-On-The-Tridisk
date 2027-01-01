import Tridisk.Certificates.PinnedLevelFourArithmetic

/-! Exact positivity of the level-three Gram and its three pinned shift defects. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem level_three_psd : (realMatrix levelThreeGram).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier0 _ factor0
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact symmetricTable_symm _
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 20, fastDominantRow factorScale factorMultiplier0 levelThreeGram factor0 j = true := by
      apply cases20
      all_goals decide +kernel
    exact rows i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem third_defect_0_psd : (realMatrix (thirdDefect 0)).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier1 _ factor1
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact thirdDefect_symmetric 0
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 10, fastDominantRow factorScale factorMultiplier1 (thirdDefect 0) factor1 j = true := by
      apply cases10
      all_goals decide +kernel
    exact rows i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem third_defect_1_psd : (realMatrix (thirdDefect 1)).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier2 _ factor2
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact thirdDefect_symmetric 1
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 10, fastDominantRow factorScale factorMultiplier2 (thirdDefect 1) factor2 j = true := by
      apply cases10
      all_goals decide +kernel
    exact rows i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem third_defect_2_psd : (realMatrix (thirdDefect 2)).PosSemidef := by
  apply integerPSD_of_factor factorScale factorMultiplier3 _ factor3
  · decide +kernel
  · decide +kernel
  · apply factorRemainder_symmetric
    exact thirdDefect_symmetric 2
  · apply factorDominant_of_fastDominant
    apply List.all_eq_true.mpr
    intro i _
    have rows : ∀ j : Fin 10, fastDominantRow factorScale factorMultiplier3 (thirdDefect 2) factor3 j = true := by
      apply cases10
      all_goals decide +kernel
    exact rows i

end Tridisk.Certificates.PinnedLevelFour
