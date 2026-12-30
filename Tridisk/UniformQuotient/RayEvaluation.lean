import Tridisk.UniformQuotient.RayTuple
import Tridisk.UniformQuotient.RayConstant
import Tridisk.FiniteMoments.OrbitGram

/-! The selected coefficients add with the same sign in the nilpotent corner. -/

namespace Tridisk.Ray

open scoped BigOperators
open Tridisk.FiniteMoments

theorem rayOperator_pow {n : ℕ} (hn : 0 < n) (μ : Point) (k : ℕ) :
    rayOperator n μ ^ k = rayOperator n (k • μ) := by
  induction k with
  | zero => simp [rayOperator_zero hn]
  | succ k ih =>
      rw [pow_succ, ih, rayOperator_mul hn, succ_nsmul]

theorem rayOperator_list {n : ℕ} (hn : 0 < n) (l : List Point) :
    (l.map (rayOperator n)).prod = rayOperator n l.sum := by
  induction l with
  | nil => simp [rayOperator_zero hn]
  | cons μ l ih => simp [ih, rayOperator_mul hn]

theorem rayOperator_monomial {n : ℕ} (hn : 0 < n) (μ : Point) :
    (List.ofFn fun j => (rayTuple hn).operator j ^ μ j).prod = rayOperator n μ := by
  have he : (∑ j, μ j • pointUnit j) = μ := by
    funext i
    simp [pointUnit, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, nsmul_eq_mul, mul_ite,
      eq_comm]
  have hh : (List.ofFn fun j => (rayTuple hn).operator j ^ μ j) =
      (List.ofFn fun j => μ j • pointUnit j).map (rayOperator n) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact rayOperator_pow hn _ _
  rw [hh, rayOperator_list hn, List.sum_ofFn, he]

theorem rayTuple_jointlyNilpotent {n : ℕ} (hn : 0 < n) :
    JointlyNilpotent (rayTuple hn) (3 * rayLimit n) := by
  apply (jointlyNilpotent_iff _).mpr
  intro μ hμ
  rw [evaluationHom_eq_evaluate]
  change evaluate (MvPolynomial.monomial (asFinsupp μ) 1) (rayTuple hn) = 0
  unfold evaluate
  rw [MvPolynomial.sum_monomial_eq (by simp), one_smul]
  simp only [asFinsupp_apply]
  rw [rayOperator_monomial hn]
  exact rayOperator_eq_zero_of_sum_large (by simpa [degree] using hμ)

noncomputable def rayInitial (n : ℕ) : RaySpace n := EuclideanSpace.single (Sum.inl (rayCubeZero n)) 1

def rayTerminal (n : ℕ) : RayIndex n := Sum.inr (rayCubeZero n)

noncomputable def evaluateCorner {n : ℕ} (F : Operator (RaySpace n)) : ℂ :=
  F (rayInitial n) (rayTerminal n)

theorem evaluateCorner_norm_le {n : ℕ} (F : Operator (RaySpace n)) :
    ‖evaluateCorner F‖ ≤ ‖F‖ := by
  have he : ‖F (rayInitial n)‖ ≤ ‖F‖ := by
    simpa [rayInitial, EuclideanSpace.norm_single] using F.le_opNorm (rayInitial n)
  apply le_trans ?_ he
  unfold evaluateCorner
  rw [EuclideanSpace.norm_eq]
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mpr
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖F (rayInitial n) i‖) (Finset.mem_univ _)

theorem rayOperator_corner {n : ℕ} (hn : 0 < n) (μ : Point) :
    evaluateCorner (rayOperator n μ) =
      @ite _ (∃ s : Leaf n, μ = exponent s) (Classical.propDecidable _) (decrement n : ℂ) 0 := by
  classical
  change (rayMatrix n μ).toEuclideanLin (rayInitial n) (rayTerminal n) = _
  change ((rayMatrix n μ).mulVec (Pi.single (Sum.inl (rayCubeZero n)) 1))
      (Sum.inr (rayCubeZero n)) = _
  rw [Matrix.mulVec_single_one]
  exact rayMatrix_corner hn μ

theorem raySelectedCoefficient_corner {n : ℕ} (hn : 0 < n) (p : Polynomial 3) :
    evaluateCorner (evaluate p (rayTuple hn)) =
      (decrement n : ℂ) * ∑ s : Leaf n, MvPolynomial.coeff (asFinsupp (exponent s)) p := by
  classical
  have hsel (m : Coordinate →₀ ℕ) :
      @ite _ (∃ s : Leaf n, (m : Point) = exponent s) (Classical.propDecidable _)
        (decrement n : ℂ) 0 =
        ∑ s : Leaf n, if m = asFinsupp (exponent s) then (decrement n : ℂ) else 0 := by
    by_cases he : ∃ s : Leaf n, (m : Point) = exponent s
    · obtain ⟨s, hs⟩ := he
      have hm : m = asFinsupp (exponent s) := by ext j; exact congrFun hs j
      rw [if_pos ⟨s,hs⟩, Finset.sum_eq_single s]
      · simp [hm]
      · intro t _ hts
        have hne : m ≠ asFinsupp (exponent t) := by
          intro h
          apply hts
          apply exponent_injective
          funext j
          exact ((congrFun (congrArg Finsupp.toFun h) j).symm.trans (congrFun hs j))
        simp [hne]
      · simp
    · rw [if_neg he]
      symm
      apply Finset.sum_eq_zero
      intro s _
      have hne : m ≠ asFinsupp (exponent s) := fun h => he ⟨s, funext (fun j => by simp [h])⟩
      simp [hne]
  unfold evaluate Finsupp.sum evaluateCorner
  simp only [Finsupp.sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [rayOperator_monomial hn]
  change EuclideanSpace.projₗ (rayTerminal n)
    (∑ m ∈ p.support, MvPolynomial.coeff m p • (rayOperator n m) (rayInitial n)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ m ∈ p.support, MvPolynomial.coeff m p * evaluateCorner (rayOperator n m)) = _
  simp_rw [rayOperator_corner hn, hsel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mul_ite, mul_zero]
  by_cases hmem : asFinsupp (exponent s) ∈ p.support
  · rw [Finset.sum_ite_eq', if_pos hmem, mul_comm]
  · rw [Finset.sum_ite_eq', if_neg hmem, MvPolynomial.not_mem_support_iff.mp hmem, mul_zero]

theorem ray_evaluation_lower_bound_of_coefficients {n : ℕ} (hn : 2 ≤ n) (p : Polynomial 3)
    (hcoeff : ∀ s : Leaf n, MvPolynomial.coeff (asFinsupp (exponent s)) p =
      (((sigma n * rho n ^ (n - 1)) ^ 3 : ℝ) : ℂ)) :
    Real.sqrt n / (12 * Real.exp (3 / 2)) ≤ ‖evaluate p (rayTuple (by omega : 0 < n))‖ := by
  have hn₀ : 0 < n := by omega
  have h₁ := evaluateCorner_norm_le (evaluate p (rayTuple hn₀))
  rw [raySelectedCoefficient_corner hn₀ p, Finset.sum_congr rfl (fun s _ => hcoeff s)] at h₁
  have he : ‖(decrement n : ℂ) *
      ∑ _ : Leaf n, (((sigma n * rho n ^ (n - 1)) ^ 3 : ℝ) : ℂ)‖ =
      decrement n * (n : ℝ) ^ 3 * (sigma n * rho n ^ (n - 1)) ^ 3 := by
    simp [Fintype.card_prod, pow_succ, mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg,
      (decrement_pos hn₀).le, (sigma_pos hn).le, (rho_pos hn).le]
  rw [he] at h₁
  exact (coefficient_gain hn).trans h₁

end Tridisk.Ray

