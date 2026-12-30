import Tridisk.FreeCoordinate.FlatExterior.Chart000
import Tridisk.FreeCoordinate.FlatExterior.Chart010
import Tridisk.FreeCoordinate.FlatExterior.Chart020
import Tridisk.FreeCoordinate.FlatExterior.Chart030
import Tridisk.FreeCoordinate.FlatExterior.Chart100
import Tridisk.FreeCoordinate.FlatExterior.Chart110
import Tridisk.FreeCoordinate.FlatExterior.Chart120
import Tridisk.FreeCoordinate.FlatExterior.Chart130
import Tridisk.FreeCoordinate.FlatExterior.Chart200
import Tridisk.FreeCoordinate.FlatExterior.Chart210
import Tridisk.FreeCoordinate.FlatExterior.Chart220
import Tridisk.FreeCoordinate.FlatExterior.Chart230
import Tridisk.FreeCoordinate.FlatExterior.Chart300
import Tridisk.FreeCoordinate.FlatExterior.Chart310
import Tridisk.FreeCoordinate.FlatExterior.Chart320
import Tridisk.FreeCoordinate.FlatExterior.Chart330
import Tridisk.FreeCoordinate.FlatPatchScalar
import Tridisk.FreeCoordinate.FlatPatchSymmetry
import Tridisk.FreeCoordinate.FlatWitnessFace

/-! The global B.3 scalar maximum from exact canonical chart certificates
and the strict retained-box calculation. -/

namespace Tridisk.FreeCoordinate

open ContactGeometry Certificates.BernsteinCube
open scoped ENNReal

theorem flatExterior_certified : FlatCanonicalExterior := by
  intro r s
  fin_cases r <;> fin_cases s
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart000.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart010.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart020.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart030.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart100.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart110.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart120.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart130.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart200.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart210.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart220.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart230.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart300.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart310.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart320.certified
  · simpa [flatCanonicalRetained,Fin.ext_iff] using FlatExteriorChart330.certified

theorem flat_free_scalar_eq :
    polydiskNorm (freeFamily (flatParameter : ℝ)) =
      ENNReal.ofReal ((978+(flatParameter : ℝ))/1000) :=
  flat_free_scalar_eq_of_torus_bound (flatPoint_bound_of_canonical flatExterior_certified)

theorem flat_free_ratio :
    ENNReal.ofReal (1241/1000) * polydiskNorm (freeFamily (flatParameter : ℝ)) <
      schurAglerNorm (freeFamily (flatParameter : ℝ)) :=
  flat_free_ratio_of_scalar_bound flat_free_scalar_eq.le

theorem flatWitness_extreme_argmax (L : OrdinaryChart →L[ℝ] ℝ) :
    ∃ q ∈ ({x : OrdinaryChart | scalarChartNorm x ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      q ∈ torusFlatFace ordinaryChartExponents flatContactPoint flatNullDirection flatOrdinaryChart ∧
        ∀ y ∈ torusFlatFace ordinaryChartExponents flatContactPoint flatNullDirection flatOrdinaryChart,
          L y ≤ L q :=
  flatWitness_extreme_argmax_of_torus_bound (flatPoint_bound_of_canonical flatExterior_certified) L

end Tridisk.FreeCoordinate
