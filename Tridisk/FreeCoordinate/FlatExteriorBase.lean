import Tridisk.FreeCoordinate.FlatPatchCharts
import Tridisk.FreeCoordinate.RationalChartInterpolation

/-! The integer-square threshold in the flat exterior is an instance of
the rational defect used by the checked interpolation routine. -/

namespace Tridisk.FreeCoordinate

open Certificates.BernsteinCube

theorem flatInteger_defect_eq (r s t : Fin 4) :
    rationalDefect flatIntegerCoefficients (flatScaledValue ^ 2) 1 r s t =
      defect flatIntegerCoefficients flatScaledValue r s t := by
  funext i j k
  unfold rationalDefect
  simp [defect,pairedCube,sub_eq_add_neg]

end Tridisk.FreeCoordinate
