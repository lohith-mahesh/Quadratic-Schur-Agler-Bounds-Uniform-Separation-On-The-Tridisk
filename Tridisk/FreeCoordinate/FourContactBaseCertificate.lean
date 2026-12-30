import Tridisk.FreeCoordinate.FourContactOrbit
import Tridisk.FreeCoordinate.CanonicalFourMaxima

/-! Exact global maxima of the original rational parameter-22 polynomial. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ComplexConjugate

theorem base22_exact_four_maxima :
    ∃ a b c : ℂ, LinearIndependent ℂ ((orbitLift a b c) : Fin 4 → Fin 4 → ℂ) ∧
      ∀ x y z : ℂ, IsPinnedMaximum x y z ↔
        (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
        (x,y,z) = (conj a,conj b,conj c) ∨ (x,y,z) = (conj b,conj a,-conj c) :=
  pinnedMaximum_four_iff_of_certified fourContactCanonicalWitness

end Tridisk.FreeCoordinate
