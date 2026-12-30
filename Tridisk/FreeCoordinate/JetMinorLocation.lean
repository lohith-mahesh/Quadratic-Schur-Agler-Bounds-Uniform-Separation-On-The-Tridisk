import Tridisk.FreeCoordinate.JetMinorData
import Tridisk.FreeCoordinate.PeakCenterGradient

/-! The tiny open center neighborhood lies in the fixed outward
dyadic box used by the contact-jet arithmetic. -/

namespace Tridisk.FreeCoordinate

open Certificates

theorem peakTinyInJetMinorBox (t : Fin 3 → ℝ)
    (h : ∀ i, |t i-peakRationalCenter i| < 1/(10^55 : ℝ)) :
    jetMinorParameterBox.Encloses jetMinorScale t := by
  intro i
  have h0 := (abs_lt.mp (h i)).1
  have h1 := (abs_lt.mp (h i)).2
  have hscale : (0 : ℝ) < (jetMinorScale : ℝ) := by norm_num [jetMinorScale]
  have hl : peakRationalCenter i-1/10^55 ≤ t i := by linarith only [h0]
  have hu : t i ≤ peakRationalCenter i+1/10^55 := by linarith only [h1]
  have hlo : ((jetMinorParameterBox i).lower : ℝ) ≤
      jetMinorScale*(peakRationalCenter i-1/10^55) := by
    fin_cases i <;> norm_num [jetMinorParameterBox,jetMinorScale,peakRationalCenter]
  have hhi : (jetMinorScale : ℝ)*(peakRationalCenter i+1/10^55) ≤
      (jetMinorParameterBox i).upper := by
    fin_cases i <;> norm_num [jetMinorParameterBox,jetMinorScale,peakRationalCenter]
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left hl hscale.le),
    (mul_le_mul_of_nonneg_left hu hscale.le).trans hhi⟩

end Tridisk.FreeCoordinate
