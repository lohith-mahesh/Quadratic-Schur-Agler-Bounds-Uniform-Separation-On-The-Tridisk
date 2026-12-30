import Tridisk.FreeCoordinate.ContactMaximum
import Tridisk.FreeCoordinate.ExteriorThreshold
import Tridisk.FreeCoordinate.PeakCertificates.Chart00
import Tridisk.FreeCoordinate.PeakCertificates.Chart01
import Tridisk.FreeCoordinate.PeakCertificates.Chart02
import Tridisk.FreeCoordinate.PeakCertificates.Chart03
import Tridisk.FreeCoordinate.PeakCertificates.Chart10
import Tridisk.FreeCoordinate.PeakCertificates.Chart11
import Tridisk.FreeCoordinate.PeakCertificates.Chart12
import Tridisk.FreeCoordinate.PeakCertificates.Chart13
import Tridisk.FreeCoordinate.PeakCertificates.Chart20
import Tridisk.FreeCoordinate.PeakCertificates.Chart21
import Tridisk.FreeCoordinate.PeakCertificates.Chart22
import Tridisk.FreeCoordinate.PeakCertificates.Chart23
import Tridisk.FreeCoordinate.PeakCertificates.Chart30
import Tridisk.FreeCoordinate.PeakCertificates.Chart31
import Tridisk.FreeCoordinate.PeakCertificates.Chart32
import Tridisk.FreeCoordinate.PeakCertificates.Chart33
/-! Exterior localization of the torus maxima in Appendix B.1. -/
namespace Tridisk.FreeCoordinate
open Certificates.BernsteinCube
open scoped ComplexConjugate

theorem fourContactCanonicalWitness (r s : Fin 4) :
    OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22)
        fourThresholdNum fourThresholdDen r s 0)) := by
  fin_cases r <;> fin_cases s
  · exact PeakCertificate00.certified
  · exact PeakCertificate01.certified
  · exact PeakCertificate02.certified
  · exact PeakCertificate03.certified
  · exact PeakCertificate10.certified
  · exact PeakCertificate11.certified
  · exact PeakCertificate12.certified
  · exact PeakCertificate13.certified
  · exact PeakCertificate20.certified
  · exact PeakCertificate21.certified
  · exact PeakCertificate22.certified
  · exact PeakCertificate23.certified
  · exact PeakCertificate30.certified
  · exact PeakCertificate31.certified
  · exact PeakCertificate32.certified
  · exact PeakCertificate33.certified

theorem fourContactOrbitLocalization
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      ‖pinnedValue (manuscriptCoefficients 22) a b c‖ ≤
        ‖pinnedValue (manuscriptCoefficients 22) x y z‖) :
    ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
      let a := chart 2 (u 0)
      let b := chart 2 (u 1)
      let c := chart 0 (u 2)
      (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
        (x,y,z) = (conj a,conj b,conj c) ∨
        (x,y,z) = (conj b,conj a,-conj c) :=
  maximum_orbit_localized_of_certified fourContactCanonicalWitness x y z hx hy hz hm

theorem fourContactCanonicalExterior (r s : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hout : ¬ (fourContactRectangle r s 0).contains u) :
    Complex.normSq (pinnedValue (manuscriptCoefficients 22)
      (chart r (u 0)) (chart s (u 1)) (chart 0 (u 2))) <
    (fourThresholdNum : ℝ) / fourThresholdDen :=
  chart_normSq_strict_exterior r s 0 u hu hout (fourContactCanonicalWitness r s)

theorem fourIndependentMaximizers :
    ∃ a b c : ℂ, IsPinnedMaximum a b c ∧ IsPinnedMaximum b a (-c) ∧
      IsPinnedMaximum (conj a) (conj b) (conj c) ∧
      IsPinnedMaximum (conj b) (conj a) (-conj c) ∧
      LinearIndependent ℂ ((orbitLift a b c) : Fin 4 → Fin 4 → ℂ) :=
  fourIndependentMaximizers_of_certified fourContactCanonicalWitness

end Tridisk.FreeCoordinate
