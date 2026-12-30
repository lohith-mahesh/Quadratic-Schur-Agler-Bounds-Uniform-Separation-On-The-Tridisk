import Tridisk.FreeCoordinate.JetMinorCertificate
import Tridisk.Certificates.IntervalDeterminant

/-! The determinant of the original selected contact-jet minor,
replayed on the entire certified stationary enclosure. -/

namespace Tridisk.FreeCoordinate
open Certificates
open scoped Matrix

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem selectedJetDeterminantInterval_replay :
    ((intervalDeterminant jetMinorScale 18 jetMinorEntryBox).map fun b =>
      decide (737*jetMinorScale < 10000*b.lower ∧ 10000*b.upper < 739*jetMinorScale)) = some true := by
  decide +kernel
theorem selectedJetMinor_determinant_interval {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ)) :
    (737 : ℝ) / 10000 < (selectedJetMinor t).det ∧
      (selectedJetMinor t).det < (739 : ℝ) / 10000 := by
  have hd := selectedJetDeterminantInterval_replay
  cases h : intervalDeterminant jetMinorScale 18 jetMinorEntryBox with
  | none => simp [h] at hd
  | some b =>
    rw [h] at hd
    change some (decide (737*jetMinorScale < 10000*b.lower ∧
      10000*b.upper < 739*jetMinorScale)) = some true at hd
    have hc := of_decide_eq_true (Option.some.inj hd)
    have hs : (0 : ℤ) < jetMinorScale := by norm_num [jetMinorScale]
    have hs' : (0 : ℝ) < (jetMinorScale : ℝ) := by exact_mod_cast hs
    have he := intervalDeterminant_sound hs jetMinorEntryBox (selectedJetMinor t)
      (selectedJetMinor_entries ht) h
    have hl : (737 : ℝ) * (jetMinorScale : ℝ) < 10000 * (b.lower : ℝ) := by
      exact_mod_cast hc.1
    have hu : (10000 : ℝ) * (b.upper : ℝ) < 739 * (jetMinorScale : ℝ) := by
      exact_mod_cast hc.2
    constructor
    · by_contra hn
      have hle := mul_le_mul_of_nonneg_right (not_lt.mp hn) hs'.le
      linarith only [hl, he.1, hle]
    · by_contra hn
      have hle := mul_le_mul_of_nonneg_right (not_lt.mp hn) hs'.le
      linarith only [hu, he.2, hle]

end Tridisk.FreeCoordinate
