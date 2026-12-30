import Tridisk.FiniteMoments.OrbitGram
import Tridisk.FiniteMoments.CoefficientMoments
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The ordinary monomial coefficient chart of tridisk quadratics -/

namespace Tridisk.ContactGeometry

open FiniteMoments MvPolynomial
open scoped BigOperators

abbrev OrdinaryCoefficient := DegreeBall 3 2
abbrev OrdinaryChart := Vectors 3 2

/-- No off-diagonal doubling: every ordinary monomial has one coordinate. -/
noncomputable def chartPoly : OrdinaryChart →ₗ[ℂ] Polynomial 3 :=
  ∑ a : OrdinaryCoefficient, (monomial (asFinsupp a.val)).comp (LinearMap.proj a)

theorem chartPoly_apply (x : OrdinaryChart) :
    chartPoly x = ∑ a : OrdinaryCoefficient, monomial (asFinsupp a.val) (x a) := by
  simp [chartPoly, LinearMap.sum_apply]

private theorem monomial_degree (a : Fin 3 →₀ ℕ) :
    a.degree = degree (a : Exponent 3) := by
  unfold Finsupp.degree degree
  exact Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl)

theorem chartPoly_degree (x : OrdinaryChart) : (chartPoly x).totalDegree ≤ 2 := by
  rw [chartPoly_apply]
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_monomial_le _ _).trans ?_
  change (asFinsupp a.val).degree ≤ 2
  rw [monomial_degree, show (asFinsupp a.val : Exponent 3) = a.val from
    Finsupp.equivFunOnFinite.apply_symm_apply a.val]
  exact a.property

theorem coeff_chartPoly (x : OrdinaryChart) (a : OrdinaryCoefficient) :
    (chartPoly x).coeff (asFinsupp a.val) = x a := by
  classical
  rw [chartPoly_apply]
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hb : asFinsupp b.val ≠ asFinsupp a.val := by
      intro h
      apply hba
      apply Subtype.ext
      exact Finsupp.equivFunOnFinite.symm.injective h
    simp [hb]
  · simp

theorem chartPoly_chart (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    chartPoly (polynomialVector 2 p) = p := by
  classical
  ext m
  by_cases hm : degree (m : Exponent 3) ≤ 2
  · let a : OrdinaryCoefficient := ⟨m, hm⟩
    have he : asFinsupp a.val = m := Finsupp.equivFunOnFinite.symm_apply_apply m
    rw [← he, coeff_chartPoly, polynomialVector_apply]
    rfl
  · have hpm : p.coeff m = 0 := not_mem_support_iff.mp (fun h => by
      have hdeg : m.degree ≤ p.totalDegree := le_totalDegree h
      rw [monomial_degree] at hdeg
      exact hm (hdeg.trans hp))
    rw [hpm, chartPoly_apply]
    simp only [coeff_sum, coeff_monomial]
    apply Finset.sum_eq_zero
    intro a _
    have he : asFinsupp a.val ≠ m := by
      intro h
      apply hm
      rw [← h]
      simpa using a.property
    simp [he]

theorem polynomialVector_chartPoly (x : OrdinaryChart) :
    polynomialVector 2 (chartPoly x) = x := by
  funext a
  simpa only [polynomialVector_apply] using coeff_chartPoly x a

/-- Projection to ordinary coefficients of a specified degree. -/
def degreeMask (n : ℕ) (x : OrdinaryChart) : OrdinaryChart :=
  fun a => if degree a.val = n then x a else 0

theorem continuous_degreeMask (n : ℕ) : Continuous (degreeMask n) := by
  apply continuous_pi
  intro a
  unfold degreeMask
  split <;> first | exact continuous_apply a | exact continuous_const

theorem chartPoly_mask_homogeneous (x : OrdinaryChart) (n : ℕ) :
    (chartPoly (degreeMask n x)).IsHomogeneous n := by
  rw [chartPoly_apply]
  apply IsHomogeneous.sum
  intro a _
  by_cases h : degree a.val = n
  · apply isHomogeneous_monomial
    rw [monomial_degree, show (asFinsupp a.val : Exponent 3) = a.val from
      Finsupp.equivFunOnFinite.apply_symm_apply a.val, h]
  · simpa [degreeMask, h] using (isHomogeneous_zero (σ := Fin 3) (R := ℂ) (n := n))

theorem chartPoly_degree_split (x : OrdinaryChart) :
    chartPoly x = C (x (constantIndex 3 2)) + chartPoly (degreeMask 1 x) +
      chartPoly (degreeMask 2 x) := by
  classical
  have h0 : chartPoly (degreeMask 0 x) = C (x (constantIndex 3 2)) := by
    rw [chartPoly_apply, Finset.sum_eq_single (constantIndex 3 2)]
    · have h : asFinsupp (constantIndex 3 2).val = 0 := by
        apply Finsupp.ext
        intro i
        simp [constantIndex]
      rw [h]
      simp [degreeMask, constantIndex, monomial_zero']
    · intro a _ ha
      have hd : degree a.val ≠ 0 := by
        intro h
        apply ha
        apply Subtype.ext
        unfold degree at h
        have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a.val i))).mp h
        funext i
        exact hv i (Finset.mem_univ i)
      simp [degreeMask, hd]
    · simp
  rw [← h0, ← map_add, ← map_add]
  congr 1
  funext a
  have hd := a.property
  change x a = (if degree a.val = 0 then x a else 0) +
    (if degree a.val = 1 then x a else 0) +
    (if degree a.val = 2 then x a else 0)
  rcases (show degree a.val = 0 ∨ degree a.val = 1 ∨ degree a.val = 2 by omega) with h|h|h <;>
    simp [h]

theorem chartPoly_degreeMask_eq_homogeneousComponent (n : ℕ) (x : OrdinaryChart) :
    chartPoly (degreeMask n x) = homogeneousComponent n (chartPoly x) := by
  classical
  simp only [chartPoly_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  ext k
  rw [coeff_homogeneousComponent, coeff_monomial, coeff_monomial]
  by_cases h : k = asFinsupp a.val
  · subst k
    have he : (asFinsupp a.val : Exponent 3) = a.val :=
      Finsupp.equivFunOnFinite.apply_symm_apply a.val
    simp [degreeMask, monomial_degree, he]
  · simp [h, Ne.symm h]

end Tridisk.ContactGeometry
