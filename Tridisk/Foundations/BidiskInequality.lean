import Tridisk.Foundations.BidiskIsometricDilation
import Tridisk.Foundations.CommutingIsometryBounds
import Tridisk.FiniteMoments.FiniteDimensionalTests

/-! Andô's bidisk inequality: use the joint defect dilation in finite
dimension and then recover the full Schur–Agler norm by finite tests. -/

namespace Tridisk

open scoped ENNReal

theorem schurAglerNorm_eq_polydiskNorm_bidisk (p : Polynomial 2) :
    schurAglerNorm p = polydiskNorm p := by
  apply le_antisymm _ (polydiskNorm_le_schurAglerNorm p)
  apply FiniteMoments.schurAglerNorm_le_of_finiteDimensional_tests
  intro E g h hd T
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hfinite : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hfinite).mpr
  obtain ⟨V, P, J, hV, hPJ, hP, hJ, hinter⟩ := exists_bidisk_isometric_dilation T
  refine (norm_evaluate_le_of_intertwining p T V P J hinter hPJ hP hJ).trans ?_
  exact evaluate_le_polydiskNorm_commuting_isometries p V fun i x => by
    simpa only [map_zero, dist_zero_right] using (hV i).dist_eq x 0

end Tridisk
