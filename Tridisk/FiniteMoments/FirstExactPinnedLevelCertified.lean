import Tridisk.FiniteMoments.FirstExactPinnedLevel
import Tridisk.Certificates.PinnedLevelFourChecks

/-! Unconditional degree-four exactness from the verified rational certificate. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal

/-- The explicit rational certificate proves that level four is the first
exact pinned moment test for this quadratic. -/
theorem firstExactPinnedPolynomial_level_four_exact :
    torusNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    polydiskNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    schurAglerNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    pinnedNorm 4 firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    pinnedNorm 4 firstExactPinnedPolynomial < pinnedNorm 3 firstExactPinnedPolynomial ∧
    pinnedNorm 3 firstExactPinnedPolynomial ≤ pinnedNorm 2 firstExactPinnedPolynomial := by
  have h := firstExactPinnedPolynomial_level_four_exact_of_certificate
    Certificates.PinnedLevelFour.validCertificate
  exact ⟨h.1, h.2.1, h.2.2.1,
    firstExactPinnedPolynomial_level_four_of_certificate Certificates.PinnedLevelFour.validCertificate,
    h.2.2.2.1, h.2.2.2.2⟩

end Tridisk.FiniteMoments
