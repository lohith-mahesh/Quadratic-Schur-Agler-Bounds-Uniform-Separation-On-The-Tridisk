import Tridisk.FreeCoordinate.JetMinorFirstRow
import Tridisk.FreeCoordinate.JetMinorRowsOneToThree
import Tridisk.FreeCoordinate.JetMinorRowsFourToSix
import Tridisk.FreeCoordinate.JetMinorRowsSevenToNine
import Tridisk.FreeCoordinate.JetMinorRowsTenToTwelve
import Tridisk.FreeCoordinate.JetMinorRowsThirteenToFifteen
import Tridisk.FreeCoordinate.JetMinorRowsSixteenToSeventeen
import Tridisk.FreeCoordinate.JetMinorLocation

/-! The selected eighteen-square block is invertible throughout the
tiny stationary-contact enclosure. -/
namespace Tridisk.FreeCoordinate

open Certificates
open scoped Matrix

private theorem jetMinorEntry_checked (i j : Fin 18) : jetMinorEntryCheck i j = true := by
  fin_cases i
  · exact jetMinorEntry_firstRow j
  · exact jetMinorEntry_row1 j
  · exact jetMinorEntry_row2 j
  · exact jetMinorEntry_row3 j
  · exact jetMinorEntry_row4 j
  · exact jetMinorEntry_row5 j
  · exact jetMinorEntry_row6 j
  · exact jetMinorEntry_row7 j
  · exact jetMinorEntry_row8 j
  · exact jetMinorEntry_row9 j
  · exact jetMinorEntry_row10 j
  · exact jetMinorEntry_row11 j
  · exact jetMinorEntry_row12 j
  · exact jetMinorEntry_row13 j
  · exact jetMinorEntry_row14 j
  · exact jetMinorEntry_row15 j
  · exact jetMinorEntry_row16 j
  · exact jetMinorEntry_row17 j

private theorem jetMinorResidual_checked (i : Fin 18) :
    jetResidualCap i * 10^30 ≤ jetMinorScale := by
  fin_cases i
  · exact jetMinorResidual_firstRow
  · exact jetMinorResidual_row1
  · exact jetMinorResidual_row2
  · exact jetMinorResidual_row3
  · exact jetMinorResidual_row4
  · exact jetMinorResidual_row5
  · exact jetMinorResidual_row6
  · exact jetMinorResidual_row7
  · exact jetMinorResidual_row8
  · exact jetMinorResidual_row9
  · exact jetMinorResidual_row10
  · exact jetMinorResidual_row11
  · exact jetMinorResidual_row12
  · exact jetMinorResidual_row13
  · exact jetMinorResidual_row14
  · exact jetMinorResidual_row15
  · exact jetMinorResidual_row16
  · exact jetMinorResidual_row17

private theorem jetMinorInverse_checked (i : Fin 18) : jetInverseCap i ≤ 167*10^35 := by
  fin_cases i <;> decide +kernel

theorem selectedJetMinor_entries {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i-peakRationalCenter i| < 1/(10^55 : ℝ)) (i j : Fin 18) :
    (jetMinorEntryBox i j).Encloses jetMinorScale (selectedJetMinor t i j) :=
  selectedJetMinor_entry_of_check (peakTinyInJetMinorBox t ht) i j (jetMinorEntry_checked i j)

theorem selectedJetMinor_residual_norm {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ)) (i : Fin 18) :
    ∑ j, |(1-jetMinorApproxInverse*selectedJetMinor t) i j| ≤ 1/(10^30 : ℝ) :=
  jetResidual_norm (peakTinyInJetMinorBox t ht) jetMinorEntry_checked jetMinorResidual_checked i

theorem selectedJetMinor_inverse_norm (i : Fin 18) :
    ∑ j, |jetMinorApproxInverse i j| ≤ (167 : ℝ) :=
  jetInverse_norm jetMinorInverse_checked i

theorem selectedJetMinor_certified {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i-peakRationalCenter i| < 1/(10^55 : ℝ)) :
    Function.Injective (fun x => selectedJetMinor t *ᵥ x) :=
  selectedJetMinor_from_residual (peakTinyInJetMinorBox t ht) jetMinorEntry_checked
    jetMinorResidual_checked jetMinorInverse_checked

end Tridisk.FreeCoordinate
