import Tridisk.ContactGeometry.FourContactSecondVariation
import Tridisk.ContactGeometry.PinnedGramRealForm
import Tridisk.Foundations.ScalarTests

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal ComplexConjugate

/-- At an exactly-four nondegenerate extreme maximizer of the pinned norm,
one can choose its supporting contact probabilities so that every direction
tangent to the four scalar contacts satisfies the manuscript's
second-variation inequality. The Hessian action is expressed by the
unique solution of H w = g. -/
theorem pinnedGram_fourContact_secondVariation
    {N : ℕ} {G : Gram 3 N} (hG : IsPinnedGram G)
    (p : TridiskQuadraticCoefficients)
    (hExtreme : IsScalarQuadraticExtreme (quadraticCoefficientPolynomial p))
    [Fintype (TorusContact (quadraticCoefficientPolynomial p))]
    (hFour : Fintype.card (TorusContact (quadraticCoefficientPolynomial p)) = 4)
    (hNeg : ∀ z : TorusContact (quadraticCoefficientPolynomial p), ∀ v ≠ 0,
      torusContactHessian (quadraticCoefficientPolynomial p) z.val.val v v < 0)
    (hatt : ∀ K : Gram 3 N, IsPinnedGram K →
      gramEnergy K (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ q : Polynomial 3, q.totalDegree ≤ 2 → polydiskNorm q ≤ 1 →
      pinnedNorm N q ≤ pinnedNorm N (quadraticCoefficientPolynomial p)) :
    ∃ μ : TorusContact (quadraticCoefficientPolynomial p) → ℝ,
      (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      (∀ q, pinnedGramRealForm hG p q =
        pinnedGramRealForm hG p p * ∑ a, μ a * contactNormalAtom p a q) ∧
      ∀ h : TridiskQuadraticCoefficients, (∀ a, contactNormalAtom p a h = 0) →
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial h)) ≤
          gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)) *
            ∑ a, μ a * (‖contactCoeffEval a.val.val h‖^2 -
              2 * secondVariationCrossGradient (quadraticCoefficientPolynomial p)
                (quadraticCoefficientPolynomial h) a.val
                (secondVariationHessianSolve (quadraticCoefficientPolynomial p)
                  (quadraticCoefficientPolynomial h) a.val (hNeg a))) := by
  classical
  have hConst : polydiskNorm (C (1:ℂ) : Polynomial 3) = 1 := by
    obtain ⟨z,hz⟩ := exists_torus_norming_point (C (1:ℂ) : Polynomial 3)
    rw [polydiskNorm_eq_torusNorm,hz]
    simp
  have hConstDeg : (C (1:ℂ) : Polynomial 3).totalDegree = 0 := totalDegree_C _
  have hLower : 1 ≤ pinnedNorm N (quadraticCoefficientPolynomial p) := by
    calc
      1 = polydiskNorm (C (1:ℂ) : Polynomial 3) := hConst.symm
      _ ≤ schurAglerNorm (C (1:ℂ) : Polynomial 3) := polydiskNorm_le_schurAglerNorm _
      _ ≤ pinnedNorm N (C (1:ℂ) : Polynomial 3) :=
        schurAglerNorm_le_pinnedNorm _ (by rw [hConstDeg]; exact Nat.zero_le _)
      _ ≤ pinnedNorm N (quadraticCoefficientPolynomial p) :=
        hmax _ (by rw [hConstDeg]; decide) hConst.le
  have ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)) := by
    rw [pinnedNorm_eq_of_attains hG _ hatt] at hLower
    have hU : (1:ℝ) ≤ ‖pinnedMomentVector hG (quadraticCoefficientPolynomial p)‖ :=
      (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (by simpa using hLower)
    rw [← pinnedMomentVector_norm_sq]
    exact pow_pos (zero_lt_one.trans_le hU) 2
  let I := TorusContact (quadraticCoefficientPolynomial p)
  obtain ⟨μ,hμ,hSum,hB⟩ := pinnedGramRealForm_exists_contact_weights hG p (id : I → I)
    Function.surjective_id hExtreme.2.1 ht hatt hmax
  have hS (q : TridiskQuadraticCoefficients) :
      pinnedGramRealForm hG p q = pinnedGramRealForm hG p p * ∑ a, μ a * contactNormalAtom p a q := by
    simpa only [id_eq,contactNormalAtom_apply] using hB q
  refine ⟨μ,hμ,hSum,hS,fun h hTan => ?_⟩
  have hM : 0 ≤ pinnedGramRealForm hG p p := by
    rw [pinnedGramRealForm_diag]
    exact ht.le
  have hMax (q : TridiskQuadraticCoefficients) (A : ℝ) (_ : 1 ≤ A)
      (hQ : ∀ z : Torus 3, ‖contactCoeffEval z.val q‖^2 ≤ A) :
      pinnedGramRealForm hG q q ≤ pinnedGramRealForm hG p p * A := by
    rw [mul_comm]
    exact pinnedGramRealForm_diag_le_of_torus_bound hG p q A ht hatt hmax hQ
  have hV := fourContact_secondVariation p h (pinnedGramRealForm hG)
    (pinnedGramRealForm_symm hG) hM hExtreme hFour hNeg μ hMax hS hTan
  simpa only [pinnedGramRealForm_diag] using hV

end Tridisk.ContactGeometry
