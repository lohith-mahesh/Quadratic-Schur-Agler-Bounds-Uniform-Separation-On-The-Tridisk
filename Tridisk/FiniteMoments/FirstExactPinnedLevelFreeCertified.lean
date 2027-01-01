import Tridisk.FiniteMoments.FirstExactPinnedLevelCertified
import Tridisk.FiniteMoments.FirstExactPinnedLevelFreeLift

/-! The free-lift norm of the certified level-four example lies strictly
above the equilateral factor times its scalar norm. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal

/-- The free lift of the first-exact-level example exceeds the sharp
homogeneous tridisk factor, although the pinned norm is already exact
at level four. -/
theorem firstExactPinnedPolynomial_free_exceeds_gamma :
    ENNReal.ofReal gamma * polydiskNorm firstExactPinnedPolynomial <
      schurAglerNorm (homogeneousLift firstExactPinnedPolynomial) :=
  firstExactPinnedPolynomial_free_exceeds_gamma_of_certificate
    Tridisk.Certificates.PinnedLevelFour.validCertificate

end Tridisk.FiniteMoments
