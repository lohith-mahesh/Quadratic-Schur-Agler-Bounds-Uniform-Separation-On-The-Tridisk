import Tridisk.FreeCoordinate.FourContactCayley
import Tridisk.FreeCoordinate.RationalChartDefect

/-! The exact stationary vectors use the same rational Cayley coordinates
as the B.1 peak boxes. -/

namespace Tridisk.FreeCoordinate.FourContact

open Certificates.BernsteinCube Complex
open scoped BigOperators

noncomputable def centerParameter (s : Fin 4) (d : Fin 3) : ℝ :=
  (pointParameters s d : ℝ) / (cayleyScale : ℝ)

theorem pointValue_chart (s : Fin 4) (d : Fin 3) :
    pointValue s d = chart (pointRotation s d) (centerParameter s d) := by
  have hS : cayleyScale ≠ 0 := by norm_num [cayleyScale]
  unfold centerParameter
  rw [chartFraction _ _ _ hS]
  have hrot (r : Fin 4) : complexPair (rotation r) = (turn r : ℂ) := by
    fin_cases r <;> apply Complex.ext <;>
      norm_num [rotation, turn, complexPair, GaussianInt.to_real_re, GaussianInt.to_real_im] <;> rfl
  have hpair (a b : ℤ) :
      complexPair (b ^ 2 - a ^ 2, 2 * b * a) =
        ((⟨b ^ 2 - a ^ 2, 2 * a * b⟩ : GaussianInt) : ℂ) := by
    apply Complex.ext <;>
      simp [complexPair, GaussianInt.to_real_re, GaussianInt.to_real_im] <;> ring
  unfold pointValue cayleyValue cayleyNumerator cayleyDenominator chartInteger chartDenominator
  rw [complexPair_mul, hrot, hpair, GaussianInt.toComplex_mul]

end Tridisk.FreeCoordinate.FourContact
