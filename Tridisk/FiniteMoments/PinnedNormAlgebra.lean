import Tridisk.FiniteMoments.PinnedMaximum
import Tridisk.FiniteMoments.CoefficientMoments

/-! Algebraic norm properties of the pinned coefficient test. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal
open MvPolynomial

variable {d N : ℕ} {G : Gram d N}

@[simp] theorem pinnedMomentVector_add (hG : IsPinnedGram G) (p q : Polynomial d) :
    pinnedMomentVector hG (p+q) = pinnedMomentVector hG p + pinnedMomentVector hG q :=
  (polynomialMomentLinear hG.posSemidef).map_add p q

@[simp] theorem pinnedMomentVector_smul (hG : IsPinnedGram G) (a : ℂ) (p : Polynomial d) :
    pinnedMomentVector hG (a • p) = a • pinnedMomentVector hG p :=
  (polynomialMomentLinear hG.posSemidef).map_smul a p

theorem pinnedNorm_add_le (N : ℕ) (p q : Polynomial d) :
    pinnedNorm N (p+q) ≤ pinnedNorm N p + pinnedNorm N q := by
  obtain ⟨G, hG, hg⟩ := pinnedNorm_attains N (p+q)
  rw [hg, pinnedMomentVector_add]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (pinnedMoment_le_pinnedNorm hG p)
      (pinnedMoment_le_pinnedNorm hG q)))

theorem pinnedNorm_toReal_add_le (N : ℕ) (p q : Polynomial d) :
    (pinnedNorm N (p+q)).toReal ≤ (pinnedNorm N p).toReal + (pinnedNorm N q).toReal := by
  rw [← ENNReal.toReal_add (pinnedNorm_ne_top N p) (pinnedNorm_ne_top N q)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨pinnedNorm_ne_top N p, pinnedNorm_ne_top N q⟩)
    (pinnedNorm_add_le N p q)

@[simp] theorem pinnedMomentVector_C (hG : IsPinnedGram G) (c : ℂ) :
    pinnedMomentVector hG (C c) = c • pinnedUnit hG := by
  classical
  have h : Finsupp.equivFunOnFinite.symm (constantIndex d N).val = (0 : Fin d →₀ ℕ) := by
    apply Finsupp.ext
    intro i
    simp [constantIndex]
  have he : polynomialVector N (C c) = Pi.single (constantIndex d N) c := by
    simpa [h] using polynomialVector_monomial (constantIndex d N) c
  rw [pinnedMomentVector, he]
  change (gramKernel G).mkQ (Pi.single (constantIndex d N) c) = _
  rw [pinnedUnit, pinnedBasis]
  have hv : (Pi.single (constantIndex d N) c : Vectors d N) =
      c • (Pi.single (constantIndex d N) 1 : Vectors d N) := by
    funext i
    by_cases hi : i = constantIndex d N <;> simp [Pi.single_apply, hi]
  rw [hv]
  exact (gramKernel G).mkQ.map_smul c _

@[simp] theorem pinnedNorm_C (N : ℕ) (c : ℂ) :
    pinnedNorm N (C c : Polynomial d) = ENNReal.ofReal ‖c‖ := by
  obtain ⟨G, hG, hg⟩ := pinnedNorm_attains N (C c : Polynomial d)
  rw [hg, pinnedMomentVector_C, norm_smul, pinnedUnit_norm, mul_one]

end Tridisk.FiniteMoments
