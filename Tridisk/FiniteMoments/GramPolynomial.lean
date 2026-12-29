import Tridisk.FiniteMoments.GramRealization
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Polynomial moments of feasible Grams

The truncated coefficient vector is exactly the orbit of the constant vector
under polynomial evaluation in the Gram realization.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal

variable {d N : ℕ} {G : Gram d N}

private def exponentWord (m : Fin d →₀ ℕ) : List (Fin d) :=
  (List.ofFn fun i => List.replicate (m i) i).flatten

private theorem wordExponent_exponentWord (m : Fin d →₀ ℕ) :
    wordExponent (exponentWord m) = m := by
  funext j
  simp only [wordExponent, exponentWord, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, List.map_replicate, List.sum_replicate,
    List.sum_ofFn, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, coordinate]
  simp [coordinate, mul_ite, eq_comm]

private theorem prod_exponentWord {M : Type*} [Monoid M] (a : Fin d → M)
    (m : Fin d →₀ ℕ) :
    ((exponentWord m).map a).prod = (List.ofFn fun i => a i ^ m i).prod := by
  simp [exponentWord, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def]

private noncomputable def monomialVector (N : ℕ) (m : Exponent d) (c : ℂ) : Vectors d N := by
  classical
  exact if h : degree m ≤ N then Pi.single ⟨m, h⟩ c else 0

private theorem word_orbit (hG : IsFeasibleGram G) (w : List (Fin d)) :
    ((w.map (hilbertShift hG)).prod) (gramUnit hG) =
      Submodule.Quotient.mk (monomialVector N (wordExponent w) 1) := by
  classical
  rw [hilbertWord_apply, gramUnit, quotientShiftProduct_mk, shiftProduct_eq_translate]
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (DegreeBall d N)
  change (gramKernel G).mkQ (e (translate ℂ N (wordExponent w)
    (e.symm (Pi.single (constantIndex d N) 1)))) = _
  rw [show e.symm (Pi.single (constantIndex d N) 1) = Finsupp.single (constantIndex d N) 1
      from Finsupp.linearEquivFunOnFinite_symm_single .., translate_single]
  by_cases h : w.length ≤ N
  · simp [monomialVector, advance, constantIndex, h, e]
  · simp [monomialVector, advance, constantIndex, h, e]

/-- The coefficients of the polynomial at exponents within the cutoff. -/
noncomputable def polynomialVector (N : ℕ) (p : Polynomial d) : Vectors d N :=
  p.sum fun m c => monomialVector N m c

@[simp] theorem polynomialVector_apply (p : Polynomial d) (a : DegreeBall d N) :
    polynomialVector N p a = MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm a.val) p := by
  classical
  let m := Finsupp.equivFunOnFinite.symm a.val
  have hm : (m : Exponent d) = a.val := Finsupp.equivFunOnFinite.apply_symm_apply a.val
  simp only [polynomialVector, MvPolynomial.sum_def, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · have h : degree (m : Exponent d) ≤ N := hm ▸ a.property
    have ha : (⟨(m : Exponent d), h⟩ : DegreeBall d N) = a := Subtype.ext hm
    rw [monomialVector, dif_pos h, ha, Pi.single_eq_same]
  · intro b _ hbm
    by_cases h : degree (b : Exponent d) ≤ N
    · have hba : (⟨(b : Exponent d), h⟩ : DegreeBall d N) ≠ a := fun e =>
        hbm <| Finsupp.ext (congrFun ((congrArg Subtype.val e).trans hm.symm))
      simp [monomialVector, h, Pi.single_apply, hba, Ne.symm hba]
    · simp [monomialVector, h]
  · intro h
    simp [MvPolynomial.not_mem_support_iff.mp h, monomialVector]

theorem evaluate_gramUnit (hG : IsFeasibleGram G) (p : Polynomial d) :
    evaluate p (gramTuple hG) (gramUnit hG) = (gramKernel G).mkQ (polynomialVector N p) := by
  classical
  unfold evaluate polynomialVector
  simp only [MvPolynomial.sum_def, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (MvPolynomial.coeff m p) •
      (List.ofFn fun i => hilbertShift hG i ^ m i).prod (gramUnit hG) = _
  rw [← prod_exponentWord, word_orbit, wordExponent_exponentWord]
  change (MvPolynomial.coeff m p) • (gramKernel G).mkQ (monomialVector N m 1) = _
  rw [← map_smul]
  congr 1
  by_cases h : degree (m : Exponent d) ≤ N
  · ext a
    by_cases ha : (⟨(m : Exponent d), h⟩ : DegreeBall d N) = a <;>
      simp [monomialVector, h, Pi.single_apply, Pi.smul_apply, ha, eq_comm, smul_eq_mul]
  · simp [monomialVector, h]

theorem evaluate_gramUnit_norm_sq (hG : IsFeasibleGram G) (p : Polynomial d) :
    ‖evaluate p (gramTuple hG) (gramUnit hG)‖ ^ 2 = gramEnergy G (polynomialVector N p) := by
  rw [gramHilbert_norm_sq, evaluate_gramUnit, Submodule.mkQ_apply, quotientEnergy_mk]

theorem gramMoment_le_schurAglerNorm (hG : IsFeasibleGram G) (p : Polynomial d) :
    ENNReal.ofReal (Real.sqrt (gramEnergy G (polynomialVector N p))) ≤ schurAglerNorm p := by
  rw [← evaluate_gramUnit_norm_sq hG p, Real.sqrt_sq (norm_nonneg _)]
  apply le_trans _ (evaluation_le_schurAglerNorm p (gramTuple hG))
  apply ENNReal.ofReal_le_ofReal
  simpa only [gramUnit_norm, mul_one] using
    (evaluate p (gramTuple hG)).le_opNorm (gramUnit hG)

/-- Every basis class is the image of the unit constant under a contractive word. -/
theorem gramBasisNorm_le_one (hG : IsFeasibleGram G) (a : DegreeBall d N) :
    letI := Classical.decEq (DegreeBall d N)
    @norm (GramHilbert hG.posSemidef) _ (Submodule.Quotient.mk (Pi.single a 1)) ≤ 1 := by
  classical
  let m := Finsupp.equivFunOnFinite.symm a.val
  have hm : (m : Exponent d) = a.val := Finsupp.equivFunOnFinite.apply_symm_apply a.val
  have h : degree (m : Exponent d) ≤ N := hm ▸ a.property
  have ha : (⟨(m : Exponent d), h⟩ : DegreeBall d N) = a := Subtype.ext hm
  have horbit := word_orbit hG (exponentWord m)
  rw [wordExponent_exponentWord, monomialVector, dif_pos h, ha] at horbit
  rw [← horbit]
  generalize hw : exponentWord m = w
  clear hw
  induction w with
  | nil => simpa using (gramUnit_norm hG).le
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    exact ((hilbertShift hG i).le_opNorm _).trans
      (mul_le_one₀ ((gramTuple hG).contractive i) (norm_nonneg _) ih)

end Tridisk.FiniteMoments
