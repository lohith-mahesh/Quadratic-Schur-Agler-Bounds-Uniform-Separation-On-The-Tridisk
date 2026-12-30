import Tridisk.FreeCoordinate.ContactJetMatrix
import Tridisk.FreeCoordinate.ContactJetVariation

/-! First variations of the original ordered five-jet rows. The external
curve parameter moves both the polynomial and its contact angles. The
angular tangent rows differentiate the test monomial while holding the
contact covector fixed, just as in `peakJetRow`. -/

namespace Tridisk.FreeCoordinate

open Complex Certificates.PinnedDual Filter
open scoped Topology
open scoped BigOperators ComplexConjugate

noncomputable def contactJetWeight (x : Fin 3 → ℝ) (j : Fin 10) : ℝ :=
  ∑ i, x i * (contactJetDegree j i : ℝ)

noncomputable def movingContact (z : Fin 3 → ℂ) (θ : ℝ → Fin 3 → ℝ)
    (t : ℝ) (i : Fin 3) : ℂ :=
  z i * exp ((θ t i : ℂ) * I)

private theorem contactJetDegree_table (j : Fin 10) :
    contactJetDegree j =
    (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 0, 0], ![0, 2, 0],
      ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 10 → Fin 3 → ℤ) j :=
  rfl

theorem movingContact_monomial (z : Fin 3 → ℂ) (θ : ℝ → Fin 3 → ℝ)
    (t : ℝ) (j : Fin 10) :
    contactJetMonomial (movingContact z θ t) j =
      contactJetMonomial z j * exp ((contactJetWeight (θ t) j : ℂ) * I) := by
  fin_cases j <;>
    simp [movingContact, contactJetMonomial, contactJetWeight, contactJetDegree_table, Fin.sum_univ_three, mul_pow, Complex.ofReal_add, Complex.ofReal_mul,
      add_mul, Complex.exp_add, pow_two, mul_two, two_mul] <;> ring

theorem contactJetWeight_hasDerivAt {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0) (j : Fin 10) :
    HasDerivAt (fun t => contactJetWeight (θ t) j) (contactJetWeight ξ j) 0 := by
  unfold contactJetWeight
  exact HasDerivAt.sum fun i _ => (hθ i).mul_const _

theorem movingContact_monomial_hasDerivAt (z : Fin 3 → ℂ)
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (j : Fin 10) :
    HasDerivAt (fun t => contactJetMonomial (movingContact z θ t) j)
      (contactJetMonomial z j * I * (contactJetWeight ξ j : ℂ)) 0 := by
  have h := (((contactJetWeight_hasDerivAt hθ j).ofReal_comp.mul_const I).cexp).const_mul
    (contactJetMonomial z j)
  simp_rw [movingContact_monomial]
  have hz : contactJetWeight (θ 0) j = 0 := by simp [hzero, contactJetWeight]
  simpa only [hz, ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    mul_assoc, mul_comm I] using h

noncomputable def contactJetPolynomial (a : Fin 10 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  ∑ j, a j * contactJetMonomial z j

noncomputable def originalContactCoefficients : Fin 10 → ℂ :=
  ![167/1000, -407/1000, -407/1000, 0, 111/1000, 111/1000, 22/1000,
    -225/1000, 180/1000, -180/1000]

theorem originalContactPolynomial_eq (z : Fin 3 → ℂ) :
    contactJetPolynomial originalContactCoefficients z = peakDatumValue z := by
  rw [peakDatumValue, manuscriptPinned_eval]
  simp [contactJetPolynomial, originalContactCoefficients, contactJetMonomial,
    Fin.sum_univ_succ]
  ring

noncomputable def contactJetMoment (a : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (i : Fin 3) : ℂ :=
  ∑ j, a j * (contactJetDegree j i : ℂ) * contactJetMonomial z j

noncomputable def contactJetValueVariation
    (a h : Fin 10 → ℂ) (z : Fin 3 → ℂ) (ξ : Fin 3 → ℝ) : ℂ :=
  contactJetPolynomial h z + I * ∑ i, (ξ i : ℂ) * contactJetMoment a z i

theorem contactJetPolynomial_hasDerivAt (z : Fin 3 → ℂ)
    {a : ℝ → Fin 10 → ℂ} {h : Fin 10 → ℂ}
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha : ∀ j, HasDerivAt (fun t => a t j) (h j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0) :
    HasDerivAt (fun t => contactJetPolynomial (a t) (movingContact z θ t))
      (contactJetValueVariation (a 0) h z ξ) 0 := by
  unfold contactJetPolynomial
  have hz : movingContact z θ 0 = z := by funext i; simp [movingContact, hzero]
  convert (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
    (ha j).mul (movingContact_monomial_hasDerivAt z hzero hθ j)) using 1
  rw [contactJetValueVariation]
  simp only [hz, contactJetPolynomial, contactJetMoment, contactJetWeight, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

noncomputable def contactJetRowFactor (row : Fin 5) (j : Fin 10) : ℂ :=
  ![1,-I,I*(contactJetDegree j 0 : ℂ),I*(contactJetDegree j 1 : ℂ),
    I*(contactJetDegree j 2 : ℂ)] row

noncomputable def movingPeakJetEntry (p m : ℂ) (row : Fin 5)
    (imaginary : Bool) (j : Fin 10) : ℝ :=
  ((if imaginary then I else 1) * contactJetRowFactor row j * (conj p * m)).re

theorem movingPeakJetEntry_at_base (z : Fin 3 → ℂ) (row : Fin 5)
    (imaginary : Bool) (j : Fin 10) :
    movingPeakJetEntry (peakDatumValue z) (contactJetMonomial z j) row imaginary j =
      if imaginary then -(peakJetRow z row j).im else (peakJetRow z row j).re := by
  rw [peakJetRow_formula]
  cases imaginary <;> fin_cases row <;>
    simp [movingPeakJetEntry, contactJetRowFactor, mul_assoc, Complex.mul_re, Complex.mul_im]

theorem movingPeakJetEntry_hasDerivAt (z : Fin 3 → ℂ)
    {a : ℝ → Fin 10 → ℂ} {h : Fin 10 → ℂ}
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha : ∀ j, HasDerivAt (fun t => a t j) (h j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (row : Fin 5) (imaginary : Bool) (j : Fin 10) :
    HasDerivAt
      (fun t => movingPeakJetEntry (contactJetPolynomial (a t) (movingContact z θ t))
        (contactJetMonomial (movingContact z θ t) j) row imaginary j)
      (((if imaginary then I else 1) * contactJetRowFactor row j) *
        (conj (contactJetValueVariation (a 0) h z ξ) * contactJetMonomial z j +
          (conj (contactJetPolynomial (a 0) z) * contactJetMonomial z j) *
          I * (contactJetWeight ξ j : ℂ))).re 0 := by
  have hz : movingContact z θ 0 = z := by funext i; simp [movingContact, hzero]
  have hm : HasDerivAt (fun t => contactJetMonomial (movingContact z θ t) j)
      (contactJetMonomial (movingContact z θ 0) j * I * (contactJetWeight ξ j : ℂ)) 0 := by
    rw [hz]
    exact movingContact_monomial_hasDerivAt z hzero hθ j
  simpa only [movingPeakJetEntry, hz] using
    (realJetVariation (m := fun t => contactJetMonomial (movingContact z θ t) j)
      (w := contactJetWeight ξ j) (a := (if imaginary then I else 1) * contactJetRowFactor row j)
      (contactJetPolynomial_hasDerivAt z ha hzero hθ)
      hm)

theorem angularContact_coordinate_derivative (a : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (i : Fin 3) :
    HasDerivAt (fun t => normSq (contactJetPolynomial a
      (movingContact z (fun s k => if k = i then s else 0) t)))
      (2 * (conj (contactJetPolynomial a z) * (I * contactJetMoment a z i)).re) 0 := by
  let ξ : Fin 3 → ℝ := fun k => if k = i then 1 else 0
  have hz : (fun k : Fin 3 => if k = i then (0 : ℝ) else 0) = 0 := by
    funext k; simp
  have hv (k : Fin 3) : HasDerivAt (fun s : ℝ => if k = i then s else 0) (ξ k) 0 := by
    by_cases hki : k = i
    · simpa [ξ, hki] using hasDerivAt_id (0 : ℝ)
    · simpa [ξ, hki] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hp := contactJetPolynomial_hasDerivAt z
    (a := fun _ => a) (h := fun _ => 0) (fun j => hasDerivAt_const (0 : ℝ) (a j)) hz hv
  have ht : movingContact z (fun s k => if k = i then s else 0) 0 = z := by
    funext k; simp [movingContact]
  have hV : contactJetValueVariation a (fun _ => 0) z ξ = I * contactJetMoment a z i := by
    have hξ (j : Fin 3) : (ξ j : ℂ) = if j = i then 1 else 0 := by
      by_cases hji : j = i <;> simp [ξ, hji]
    simp [contactJetValueVariation, contactJetPolynomial, hξ, ite_mul]
  rw [hV] at hp
  simpa only [ht] using derivative_normSq hp

/-- The stationary angular gradient is (2,mathrm{Re}(ar p,iM)),
where (M) is the weighted moment without the factor (i). -/
theorem stationaryGradient_hasDerivAt {p m : ℝ → ℂ} {dp dm : ℂ}
    (hp : HasDerivAt p dp 0) (hm : HasDerivAt m dm 0) :
    HasDerivAt (fun t => 2 * (conj (p t) * (I * m t)).re)
      (2 * (conj dp * (I * m 0) + conj (p 0) * (I * dm)).re) 0 := by
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hr := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.mul (hm.const_mul I))).const_mul 2
  simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.reCLM_apply] using hr

noncomputable def contactJetWeighted (a : Fin 10 → ℂ) (i : Fin 3) : Fin 10 → ℂ :=
  fun j => a j * (contactJetDegree j i : ℂ)

theorem contactJetMoment_eq (a : Fin 10 → ℂ) (z : Fin 3 → ℂ) (i : Fin 3) :
    contactJetMoment a z i = contactJetPolynomial (contactJetWeighted a i) z := rfl

theorem contactJetMoment_hasDerivAt (z : Fin 3 → ℂ)
    {a : ℝ → Fin 10 → ℂ} {h : Fin 10 → ℂ}
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha : ∀ j, HasDerivAt (fun t => a t j) (h j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (i : Fin 3) :
    HasDerivAt (fun t => contactJetMoment (a t) (movingContact z θ t) i)
      (contactJetValueVariation (contactJetWeighted (a 0) i) (contactJetWeighted h i) z ξ) 0 := by
  simp_rw [contactJetMoment_eq]
  exact contactJetPolynomial_hasDerivAt z
    (a := fun t => contactJetWeighted (a t) i)
    (h := contactJetWeighted h i) (fun j => (ha j).mul_const _) hzero hθ

theorem stationaryContact_linearizedGradient (z : Fin 3 → ℂ)
    {a : ℝ → Fin 10 → ℂ} {h : Fin 10 → ℂ}
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha : ∀ j, HasDerivAt (fun t => a t j) (h j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (i : Fin 3)
    (hstationary : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * (conj (contactJetPolynomial (a t) (movingContact z θ t)) *
      (I * contactJetMoment (a t) (movingContact z θ t) i)).re = 0) :
    (conj (contactJetValueVariation (a 0) h z ξ) * (I * contactJetMoment (a 0) z i) +
      conj (contactJetPolynomial (a 0) z) *
        (I * contactJetValueVariation (contactJetWeighted (a 0) i)
          (contactJetWeighted h i) z ξ)).re = 0 := by
  have hz : movingContact z θ 0 = z := by funext k; simp [movingContact, hzero]
  have hh := stationaryGradient_hasDerivAt
    (contactJetPolynomial_hasDerivAt z ha hzero hθ)
    (contactJetMoment_hasDerivAt z ha hzero hθ i)
  have hd := (hh.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
    (hstationary.mono (fun _ h => h.symm))).deriv
  rw [hz, deriv_const] at hd
  linarith only [hd]

noncomputable def contactJetGradientVariation (a h : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (i : Fin 3) : ℝ :=
  2 * (conj (contactJetPolynomial h z) * (I * contactJetMoment a z i) +
    conj (contactJetPolynomial a z) * (I * contactJetMoment h z i)).re

noncomputable def contactJetAngularHessian (a : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (i j : Fin 3) : ℝ :=
  2 * (conj (I * contactJetMoment a z j) * (I * contactJetMoment a z i) +
    conj (contactJetPolynomial a z) *
      (I * (I * contactJetMoment (contactJetWeighted a i) z j))).re

theorem stationaryGradientVariation_eq (a h : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (ξ : Fin 3 → ℝ) (i : Fin 3) :
    2 * (conj (contactJetValueVariation a h z ξ) * (I * contactJetMoment a z i) +
      conj (contactJetPolynomial a z) *
        (I * contactJetValueVariation (contactJetWeighted a i)
          (contactJetWeighted h i) z ξ)).re =
      contactJetGradientVariation a h z i + ∑ j, ξ j * contactJetAngularHessian a z i j := by
  simp only [contactJetValueVariation, contactJetGradientVariation, contactJetAngularHessian,
    ← contactJetMoment_eq, map_add, map_mul, map_sum, conj_ofReal, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul, Complex.add_re, Complex.re_sum, ← Finset.sum_add_distrib]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem stationaryContact_angularVelocity (z : Fin 3 → ℂ)
    {a : ℝ → Fin 10 → ℂ} {h : Fin 10 → ℂ}
    {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha : ∀ j, HasDerivAt (fun t => a t j) (h j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (ξ i) 0)
    (i : Fin 3)
    (hstationary : ∀ᶠ t in 𝓝 (0 : ℝ),
      2 * (conj (contactJetPolynomial (a t) (movingContact z θ t)) *
        (I * contactJetMoment (a t) (movingContact z θ t) i)).re = 0) :
    ∑ j, contactJetAngularHessian (a 0) z i j * ξ j =
      -contactJetGradientVariation (a 0) h z i := by
  have hv := stationaryGradientVariation_eq (a 0) h z ξ i
  rw [stationaryContact_linearizedGradient z ha hzero hθ i hstationary, mul_zero] at hv
  calc
    _ = ∑ j, ξ j * contactJetAngularHessian (a 0) z i j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by linarith only [hv]

/-- On the baseline chart, the lifted entries agree with exactly the
symbolic entries used by the original interval certificate. -/
theorem peakJetEntryExpr_eq_moving (u : Fin 3 → ℝ) (k : Fin 4) (row : Fin 5)
    (imaginary : Bool) (j : Fin 10) :
    let z := heightContact (fun i => chart (peakRotation 2 i) (u i)) k
    (peakJetEntryExpr k row imaginary j).eval u =
      movingPeakJetEntry (peakDatumValue z) (contactJetMonomial z j) row imaginary j := by
  dsimp only
  rw [peakJetEntryExpr_evals, movingPeakJetEntry_at_base]

end Tridisk.FreeCoordinate
