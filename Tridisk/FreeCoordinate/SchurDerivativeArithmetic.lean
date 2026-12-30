import Tridisk.FreeCoordinate.SchurDerivativeTables
import Tridisk.FreeCoordinate.SchurSolveBounds

/-! Interval matrix products for the complementary Schur block. -/
namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open Certificates SchurJetEnclosures SchurVelocity
open SchurIntervalMatrices (Encloses)
open scoped Matrix BigOperators

def Bbox (i : Fin 18) (j : Fin 2) : Interval :=
  cachedEntryBox (jetMinorRows i) (remainingColumn j)

def Cbox (i : Fin 2) (j : Fin 18) : Interval :=
  cachedEntryBox (remainingRow i) (jetMinorColumns j)

def dAbox (i j : Fin 18) : Interval :=
  cachedMovingEntryBox (jetMinorRows i) (jetMinorColumns j)

def dBbox (i : Fin 18) (j : Fin 2) : Interval :=
  cachedMovingEntryBox (jetMinorRows i) (remainingColumn j)

def dCbox (i : Fin 2) (j : Fin 18) : Interval :=
  cachedMovingEntryBox (remainingRow i) (jetMinorColumns j)

def dDbox (i j : Fin 2) : Interval :=
  cachedMovingEntryBox (remainingRow i) (remainingColumn j)

def schurDerivativeBox : Fin 2 → Fin 2 → Interval :=
  let L := SchurIntervalMatrices.mul S Cbox inverseMinorBox
  let R := SchurIntervalMatrices.mul S inverseMinorBox Bbox
  SchurIntervalMatrices.add (SchurIntervalMatrices.sub dDbox (SchurIntervalMatrices.mul S dCbox R))
    (SchurIntervalMatrices.sub
      (SchurIntervalMatrices.mul S (SchurIntervalMatrices.mul S L dAbox) R)
      (SchurIntervalMatrices.mul S L dBbox))

theorem schurDerivativeBox_sound {t : Fin 3 → ℝ}
    (h : jetMinorParameterBox.Encloses S t)
    (hI : Encloses S inverseMinorBox (selectedJetMinor t)⁻¹) :
    Encloses S schurDerivativeBox (originalSchurDerivative t) := by
  let x := canonicalPoint t
  have hb : Encloses S Bbox (B x) := fun i j => cachedEntryBox_sound h (jetMinorRows i) (remainingColumn j)
  have hc : Encloses S Cbox (C x) := fun i j => cachedEntryBox_sound h (remainingRow i) (jetMinorColumns j)
  have hda : Encloses S dAbox (dA x) := fun i j => cachedMovingEntryBox_sound h (jetMinorRows i) (jetMinorColumns j)
  have hdb : Encloses S dBbox (dB x) := fun i j => cachedMovingEntryBox_sound h (jetMinorRows i) (remainingColumn j)
  have hdc : Encloses S dCbox (dC x) := fun i j => cachedMovingEntryBox_sound h (remainingRow i) (jetMinorColumns j)
  have hdd : Encloses S dDbox (dD x) := fun i j => cachedMovingEntryBox_sound h (remainingRow i) (remainingColumn j)
  have hL := SchurIntervalMatrices.encloses_mul scale_pos hc hI
  have hR := SchurIntervalMatrices.encloses_mul scale_pos hI hb
  exact SchurIntervalMatrices.encloses_add
    (SchurIntervalMatrices.encloses_sub hdd (SchurIntervalMatrices.encloses_mul scale_pos hdc hR))
    (SchurIntervalMatrices.encloses_sub
      (SchurIntervalMatrices.encloses_mul scale_pos (SchurIntervalMatrices.encloses_mul scale_pos hL hda) hR)
      (SchurIntervalMatrices.encloses_mul scale_pos hL hdb))

def lowerBound (i j : Fin 2) : ℤ := ![![20183,9211],![20183,-9213]] i j
def upperBound (i j : Fin 2) : ℤ := ![![20185,9213],![20185,-9211]] i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem schurEntryCheck (i j : Fin 2) :
    lowerBound i j * S ≤ 10000 * (schurDerivativeBox i j).lower ∧
      10000 * (schurDerivativeBox i j).upper ≤ upperBound i j * S := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem originalSchurDerivative_entry_bounds_of_inverse {t : Fin 3 → ℝ}
    (h : jetMinorParameterBox.Encloses S t)
    (hI : Encloses S inverseMinorBox (selectedJetMinor t)⁻¹) (i j : Fin 2) :
    (lowerBound i j : ℝ)/10000 ≤ originalSchurDerivative t i j ∧
      originalSchurDerivative t i j ≤ (upperBound i j : ℝ)/10000 := by
  have hs : (0 : ℝ) < S := by exact_mod_cast scale_pos
  obtain ⟨hl,hu⟩ := schurEntryCheck i j
  obtain ⟨al,au⟩ := schurDerivativeBox_sound h hI i j
  have hl' : (lowerBound i j : ℝ)*S ≤ 10000*(schurDerivativeBox i j).lower := by exact_mod_cast hl
  have hu' : 10000*(schurDerivativeBox i j).upper ≤ (upperBound i j : ℝ)*S := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_right _ hs
    nlinarith only [hl',al]
  · apply le_of_mul_le_mul_right _ hs
    nlinarith only [hu',au]

theorem originalSchurDerivative_det_interval_of_inverse {t : Fin 3 → ℝ}
    (h : jetMinorParameterBox.Encloses S t)
    (hI : Encloses S inverseMinorBox (selectedJetMinor t)⁻¹) :
    -(372/100 : ℝ) < (originalSchurDerivative t).det ∧
      (originalSchurDerivative t).det < -(371/100 : ℝ) := by
  apply schurDet_of_entry_bounds
  · exact originalSchurDerivative_entry_bounds_of_inverse h hI 0 0
  · exact originalSchurDerivative_entry_bounds_of_inverse h hI 1 0
  · exact originalSchurDerivative_entry_bounds_of_inverse h hI 0 1
  · obtain ⟨hl,hu⟩ := originalSchurDerivative_entry_bounds_of_inverse h hI 1 1
    norm_num [lowerBound,upperBound] at hl hu
    exact ⟨by linarith,by linarith⟩

end Tridisk.FreeCoordinate.SchurDerivativeReplay
