import Tridisk.ContactGeometry.DominantConstantMoment
import Tridisk.Homogeneous.CertifiedSharpBound

/-! The dominant constant face excluded by the sharp homogeneous bound. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix Tridisk.FiniteMoments
open scoped ENNReal

theorem below_gamma_of_dominantConstant (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h : polydiskNorm (C c + linearComponent l + quadraticPolynomial A) ≤ 1)
    (hc : 109853 / 128000 ≤ ‖c‖) :
    pinnedNorm 2 (C c + linearComponent l + quadraticPolynomial A) < ENNReal.ofReal gamma :=
  dominantConstant_of_homogeneous_bound c l A
    (homogeneousPolynomial_schurAgler_upper _ (quadraticComponent_homogeneous A)) h hc

end Tridisk.ContactGeometry
