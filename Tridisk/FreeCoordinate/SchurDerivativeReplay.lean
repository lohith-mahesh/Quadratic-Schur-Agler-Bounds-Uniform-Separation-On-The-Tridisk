import Tridisk.FreeCoordinate.SchurDerivativeArithmetic
import Tridisk.FreeCoordinate.SchurMinorInverse

/-! Final arithmetic enclosure after certifying the selected inverse. -/
namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open scoped Matrix

theorem originalSchurDerivative_det_interval {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i-peakRationalCenter i| < 1 / (10^55 : ℝ)) :
    -(372/100 : ℝ) < (originalSchurDerivative t).det ∧
      (originalSchurDerivative t).det < -(371/100 : ℝ) :=
  originalSchurDerivative_det_interval_of_inverse (peakTinyInJetMinorBox t ht)
    (inverseMinorBox_sound ht)

end Tridisk.FreeCoordinate.SchurDerivativeReplay
