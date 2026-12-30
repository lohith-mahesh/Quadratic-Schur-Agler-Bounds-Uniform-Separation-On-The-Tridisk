import Tridisk.ContactGeometry.ContactJetDimension
import Tridisk.Foundations.Norms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Degrees

/-! The ten monomial directions in the tridisk quadratic coefficient space. -/

namespace Tridisk.ContactGeometry

open MvPolynomial

def quadraticExponent (i : Fin 10) : Fin 3 → ℕ :=
  ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![2,0,0],
    ![0,2,0],![0,0,2],![1,1,0],![1,0,1],![0,1,1]] i

private theorem quadraticExponent_inj : Function.Injective quadraticExponent := by
  decide

private theorem quadraticExponent_degree (i : Fin 10) :
    (∑ j, quadraticExponent i j) ≤ 2 := by
  revert i
  decide

noncomputable def quadraticExponentFinsupp (i : Fin 10) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (quadraticExponent i)

private theorem quadraticExponentFinsupp_inj :
    Function.Injective quadraticExponentFinsupp :=
  Finsupp.equivFunOnFinite.symm.injective.comp quadraticExponent_inj

/-- Convert the ten coefficients to a polynomial, in degree order. -/
noncomputable def quadraticCoefficientPolynomial :
    TridiskQuadraticCoefficients →ₗ[ℂ] Polynomial 3 :=
  ∑ i, (MvPolynomial.monomial (quadraticExponentFinsupp i)).comp (LinearMap.proj i)

theorem quadraticCoefficientPolynomial_apply (a : TridiskQuadraticCoefficients) :
    quadraticCoefficientPolynomial a =
      ∑ i, monomial (quadraticExponentFinsupp i) (a i) := by
  simp [quadraticCoefficientPolynomial,LinearMap.sum_apply]

@[simp] theorem coeff_quadraticCoefficientPolynomial (a : TridiskQuadraticCoefficients)
    (i : Fin 10) : coeff (quadraticExponentFinsupp i) (quadraticCoefficientPolynomial a) = a i := by
  classical
  rw [quadraticCoefficientPolynomial_apply]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    quadraticExponentFinsupp_inj.eq_iff]
  simp

theorem quadraticCoefficientPolynomial_inj :
    Function.Injective quadraticCoefficientPolynomial := by
  intro a b hab
  funext i
  simpa only [coeff_quadraticCoefficientPolynomial] using
    congrArg (coeff (quadraticExponentFinsupp i)) hab

theorem quadraticCoefficientPolynomial_degree (a : TridiskQuadraticCoefficients) :
    (quadraticCoefficientPolynomial a).totalDegree ≤ 2 := by
  rw [quadraticCoefficientPolynomial_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  change (quadraticExponentFinsupp i).sum (fun _ n => n) ≤ 2
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [quadraticExponentFinsupp] using quadraticExponent_degree i

private theorem quadraticExponent_surj_degreeTwo (v : Fin 3 → ℕ)
    (hv : ∑ i,v i≤2) : ∃ i, quadraticExponent i=v := by
  have h (i : Fin 3) : v i≤2 :=
    (Finset.single_le_sum (fun j (_ : j∈Finset.univ) => Nat.zero_le (v j))
      (Finset.mem_univ i)).trans hv
  let w (i : Fin 3) : Fin 3 := ⟨v i,Nat.lt_succ_of_le (h i)⟩
  have hFinite : ∀ w : Fin 3 → Fin 3,
      (∑ i,(w i).val)≤2 → ∃ i, quadraticExponent i=(fun j => (w j).val) := by decide
  exact hFinite w hv

/-- The ten coefficient directions exhaust all polynomials of total degree
at most two, so five-jet injectivity is not restricted to a subspace. -/
theorem quadraticCoefficientPolynomial_surj_degreeTwo (p : Polynomial 3)
    (hp : p.totalDegree≤2) : ∃ a, quadraticCoefficientPolynomial a=p := by
  classical
  let a (i : Fin 10) := p.coeff (quadraticExponentFinsupp i)
  refine ⟨a,?_⟩
  ext m
  have hDegree : (m.sum fun _ e => e)=∑ i,m i := Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)
  by_cases hm : (m.sum fun _ e => e)≤2
  · obtain ⟨i,hi⟩ := quadraticExponent_surj_degreeTwo m (hDegree ▸ hm)
    have he : quadraticExponentFinsupp i=m := by
      unfold quadraticExponentFinsupp
      rw [hi]
      exact Finsupp.equivFunOnFinite.symm_apply_apply m
    rw [← he,coeff_quadraticCoefficientPolynomial]
  · have hzero (q : Polynomial 3) (hq : q.totalDegree≤2) : coeff m q=0 :=
      not_mem_support_iff.mp fun h => hm ((le_totalDegree h).trans hq)
    rw [hzero p hp,hzero _ (quadraticCoefficientPolynomial_degree a)]

end Tridisk.ContactGeometry
