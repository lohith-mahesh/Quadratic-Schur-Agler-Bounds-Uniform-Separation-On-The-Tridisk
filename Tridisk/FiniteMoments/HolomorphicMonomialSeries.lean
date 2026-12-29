import Tridisk.FiniteMoments.HolomorphicCoefficientTests
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute convergence of the individual Taylor monomials, and equality
of their unconditional sum with the degree-block operator evaluation. -/

namespace Tridisk.FiniteMoments

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def term (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (n : ℕ) (m : Fin d →₀ ℕ) : Operator E :=
  (taylorBlocks f n).coeff m • (List.ofFn fun i : Fin d => T.operator i ^ m i).prod

/-- Exactly the nonzero monomial coefficients, indexed by Taylor degree. -/
abbrev TaylorSupport (f : HolomorphicPolydisk d) :=
  Σ n : ℕ, {m // m ∈ (taylorBlocks f n).support}

noncomputable def taylorMonomialValue (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (a : TaylorSupport f) : Operator E :=
  term f T a.1 a.2.val

theorem taylorMonomialValue_norm_summable (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    Summable (fun a : TaylorSupport f => ‖taylorMonomialValue f T a‖) := by
  classical
  apply (summable_sigma_of_nonneg (fun a : TaylorSupport f =>
    norm_nonneg (taylorMonomialValue f T a))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have h := strict_monomial_norm_sum_summable (taylorBlocks f) (taylorBlocks_homogeneous f)
    (taylorBlocks_radialCoefficientBounds f) T hT
  have he (n : ℕ) : (∑' m : {m // m ∈ (taylorBlocks f n).support},
      ‖term f T n m.val‖) = ∑ m ∈ (taylorBlocks f n).support, ‖term f T n m‖ := by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach _ (fun m => ‖term f T n m‖)
  simpa only [taylorMonomialValue, he] using h

theorem evaluateHolomorphic_eq_tsum_monomials [CompleteSpace E] (f : HolomorphicPolydisk d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    evaluateHolomorphic f T = ∑' a : TaylorSupport f, taylorMonomialValue f T a := by
  classical
  have h := (taylorMonomialValue_norm_summable f T hT).of_norm.tsum_sigma
  have he (n : ℕ) : (∑' m : {m // m ∈ (taylorBlocks f n).support}, term f T n m.val) =
      ∑ m ∈ (taylorBlocks f n).support, term f T n m := by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach _ (term f T n)
  simpa only [evaluateHolomorphic, evaluate, MvPolynomial.sum_def, taylorMonomialValue, he]
    using h.symm

end Tridisk.FiniteMoments
