import Tridisk.FreeCoordinate.FourContactJetData

/-! The exact small-tilt coefficients are within 10⁻¹⁵ of a fixed positive
rescaling of the base. The same coefficients give the strict planar corner. -/

namespace Tridisk.FreeCoordinate.FourContact

def transferNumerator : ℤ := 999595758026504848363198033

def transferScale : ℤ := 10 ^ 27

def transferErrorScale : ℤ := 10 ^ 15

def baseCoordinate (j : Fin 20) : ℤ :=
  if j.val < 10 then
    (![167, -407, -407, 0, 111, 111, 22, -225, 180, -180] : Fin 10 → ℤ) (monomialOfColumn j)
  else 0

def transferErrorNumerator (j : Fin 20) : ℤ :=
  |(1000 * transferScale) * scaledCoefficient j -
    coefficientDenominator * transferNumerator * baseCoordinate j|

def cornerLowerNumerator : ℤ :=
  1000 * scaledCoefficient 0 -
    500 * (scaledCoefficient 1 + scaledCoefficient 2 + scaledCoefficient 7) +
    1000 * (scaledCoefficient 4 + scaledCoefficient 5 + scaledCoefficient 6) +
    866 * (scaledCoefficient 8 - scaledCoefficient 9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem transfer_error_exact :
    ((List.finRange 20).map transferErrorNumerator).sum < transferErrorScale * coefficientDenominator := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem planar_corner_lower_exact :
    1241 * coefficientDenominator < cornerLowerNumerator ∧
      scaledCoefficient 9 < scaledCoefficient 8 := by
  decide +kernel

end Tridisk.FreeCoordinate.FourContact
