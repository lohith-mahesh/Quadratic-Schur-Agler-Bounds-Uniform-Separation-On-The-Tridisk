import Tridisk.Foundations.TorusCoefficientBound
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The scalar unit ball on a finite set of monomials, in its ordinary
complex coefficient coordinates and with real convex structure. -/

namespace Tridisk.FreeCoordinate

open Complex MvPolynomial Set Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {d : ℕ}

noncomputable def coefficientPolynomial (m : ι → Fin d →₀ ℕ) (c : ι → ℂ) : Polynomial d :=
  ∑ i, MvPolynomial.monomial (m i) (c i)

noncomputable def monomialCharacter {d : ℕ} (z : Fin d → ℂ) (m : Fin d →₀ ℕ) : ℂ :=
  ∏ j, z j ^ m j

theorem eval_coefficientPolynomial (m : ι → Fin d →₀ ℕ) (z : Fin d → ℂ) (c : ι → ℂ) :
    MvPolynomial.eval z (coefficientPolynomial m c) = ∑ i, c i * monomialCharacter z (m i) := by
  simp only [coefficientPolynomial, map_sum, eval_monomial, monomialCharacter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ (by simp)]

theorem coeff_coefficientPolynomial (m : ι → Fin d →₀ ℕ) (hm : Function.Injective m)
    (c : ι → ℂ) (i : ι) : (coefficientPolynomial m c).coeff (m i) = c i := by
  classical
  simp only [coefficientPolynomial, coeff_sum, coeff_monomial, hm.eq_iff]
  simp

/-- A coefficient pairing, linear over the reals. -/
noncomputable def coefficientFunctional (w : ι → ℂ) : (ι → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun c := ∑ i, c i * w i
    map_add' c b := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' t c := by
      simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }

@[simp]
theorem coefficientFunctional_apply (w : ι → ℂ) (c : ι → ℂ) :
    coefficientFunctional w c = ∑ i, c i * w i := rfl

noncomputable def torusCoefficientBall (m : ι → Fin d →₀ ℕ) : Set (ι → ℂ) :=
  {c | ∀ z : Torus d, ‖MvPolynomial.eval z.val (coefficientPolynomial m c)‖ ≤ 1}

theorem torusCoefficientBall_iff_polydiskNorm (m : ι → Fin d →₀ ℕ) (c : ι → ℂ) :
    c ∈ torusCoefficientBall m ↔ polydiskNorm (coefficientPolynomial m c) ≤ 1 := by
  rw [polydiskNorm_eq_torusNorm, torusNorm, iSup_le_iff]
  change (∀ z : Torus d, _) ↔ _
  simp_rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (zero_le_one : (0 : ℝ) ≤ 1)]

private theorem torusCoefficientBall_iInter (m : ι → Fin d →₀ ℕ) :
    torusCoefficientBall m =
      ⋂ z : Torus d, (coefficientFunctional (monomialCharacter z.val ∘ m)) ⁻¹'
        closedBall (0 : ℂ) 1 := by
  ext c
  simp [torusCoefficientBall, eval_coefficientPolynomial, mem_closedBall, dist_zero_right]

theorem torusCoefficientBall_closed (m : ι → Fin d →₀ ℕ) :
    IsClosed (torusCoefficientBall m) := by
  rw [torusCoefficientBall_iInter]
  exact isClosed_iInter fun z ↦ isClosed_closedBall.preimage
    (coefficientFunctional (monomialCharacter z.val ∘ m)).continuous

theorem torusCoefficientBall_convex (m : ι → Fin d →₀ ℕ) :
    Convex ℝ (torusCoefficientBall m) := by
  rw [torusCoefficientBall_iInter]
  apply convex_iInter
  intro z
  exact (convex_closedBall (0 : ℂ) 1).linear_preimage
    (coefficientFunctional (monomialCharacter z.val ∘ m)).toLinearMap

theorem torusCoefficientBall_compact (m : ι → Fin d →₀ ℕ) (hm : Function.Injective m) :
    IsCompact (torusCoefficientBall m) := by
  refine (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
    (torusCoefficientBall_closed m) (fun c hc ↦ ?_)
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa only [coeff_coefficientPolynomial m hm] using
    coefficient_norm_le_of_torus_bound (coefficientPolynomial m c) (m i) zero_le_one hc

end Tridisk.FreeCoordinate
