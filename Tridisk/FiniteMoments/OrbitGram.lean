import Tridisk.FiniteMoments.GramPolynomial
import Tridisk.Foundations.EvaluationHom

/-!
# Orbit Gram matrices

The cyclic orbit of a unit vector under a jointly nilpotent tuple gives
a feasible finite coefficient test with the same polynomial moment.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def asFinsupp (m : Exponent d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m

@[simp] private theorem asFinsupp_apply (m : Exponent d) (i : Fin d) :
    asFinsupp m i = m i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply m) i

private theorem asFinsupp_add (a b : Exponent d) :
    asFinsupp (a + b) = asFinsupp a + asFinsupp b := by
  ext i
  simp

private theorem asFinsupp_coordinate (i : Fin d) :
    asFinsupp (coordinate i) = Finsupp.single i 1 := by
  classical
  ext j
  simp [coordinate, Finsupp.single_apply, eq_comm]

/-- Joint nilpotence at the cutoff in terms of all monomials beyond it. -/
def MonomialNilpotent (T : ContractionTuple d E) (N : ℕ) : Prop :=
  ∀ a : Exponent d, N < degree a →
    evaluationHom T (MvPolynomial.monomial (asFinsupp a) 1) = 0

noncomputable def monomialOrbit (T : ContractionTuple d E) (v : E) (a : Exponent d) : E :=
  evaluationHom T (MvPolynomial.monomial (asFinsupp a) 1) v

@[simp] theorem monomialOrbit_zero (T : ContractionTuple d E) (v : E) :
    monomialOrbit T v 0 = v := by
  have h : asFinsupp (0 : Exponent d) = 0 := by ext i; simp
  simp [monomialOrbit, h, MvPolynomial.monomial_zero']

theorem monomialOrbit_add_coordinate (T : ContractionTuple d E) (v : E)
    (a : Exponent d) (i : Fin d) :
    monomialOrbit T v (a + coordinate i) = T.operator i (monomialOrbit T v a) := by
  rw [add_comm]
  unfold monomialOrbit
  rw [asFinsupp_add, asFinsupp_coordinate, ← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul]
  change evaluationHom T (MvPolynomial.X i * MvPolynomial.monomial (asFinsupp a) 1) v = _
  rw [map_mul, evaluationHom_X, ContinuousLinearMap.mul_apply, one_mul]

private noncomputable def orbitMap (N : ℕ) (T : ContractionTuple d E) (v : E) :
    Vectors d N →ₗ[ℂ] E :=
  ∑ a : DegreeBall d N, (LinearMap.proj a).smulRight (monomialOrbit T v a.val)

private theorem orbitMap_apply (T : ContractionTuple d E) (v : E) (x : Vectors d N) :
    orbitMap N T v x = ∑ a : DegreeBall d N, x a • monomialOrbit T v a.val := by
  simp [orbitMap, LinearMap.sum_apply]

private theorem orbitMap_single (T : ContractionTuple d E) (v : E)
    (a : DegreeBall d N) (c : ℂ) [DecidableEq (DegreeBall d N)] :
    orbitMap N T v (Pi.single a c) = c • monomialOrbit T v a.val := by
  simp [orbitMap_apply, Pi.single_apply, ite_smul]

private theorem vectorShift_single (i : Fin d) (a : DegreeBall d N) (c : ℂ)
    [DecidableEq (DegreeBall d N)] :
    vectorShift N i (Pi.single a c) =
      match advance a (coordinate i) with
      | some b => Pi.single b c
      | none => 0 := by
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (DegreeBall d N)
  change e (translate ℂ N (coordinate i) (e.symm (Pi.single a c))) = _
  rw [show e.symm (Pi.single a c) = Finsupp.single a c from
      Finsupp.linearEquivFunOnFinite_symm_single .., translate_single]
  cases advance a (coordinate i) <;> simp [e]

private theorem orbitMap_shift (T : ContractionTuple d E) (v : E)
    (hT : MonomialNilpotent T N) (i : Fin d) (x : Vectors d N) :
    orbitMap N T v (vectorShift N i x) = T.operator i (orbitMap N T v x) := by
  classical
  let L := (orbitMap N T v).comp (vectorShift N i)
  let R := (T.operator i).toLinearMap.comp (orbitMap N T v)
  change L x = R x
  have hLR : L = R := by
    apply (Pi.basisFun ℂ (DegreeBall d N)).ext
    intro a
    simp only [L, R, Pi.basisFun_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, vectorShift_single, orbitMap_single, one_smul]
    by_cases h : degree (a.val + coordinate i) ≤ N
    · rw [advance, dif_pos h, orbitMap_single, one_smul, monomialOrbit_add_coordinate]
    · rw [advance, dif_neg h, map_zero, ← monomialOrbit_add_coordinate]
      simp [monomialOrbit, hT _ (Nat.lt_of_not_ge h)]
  rw [hLR]

/-- The Gram matrix of the degree-ball monomial orbit of a vector. -/
noncomputable def orbitGram (N : ℕ) (T : ContractionTuple d E) (v : E) : Gram d N :=
  fun a b => @inner ℂ E _ (monomialOrbit T v a.val) (monomialOrbit T v b.val)

private theorem orbitGram_hermitian (T : ContractionTuple d E) (v : E) :
    (orbitGram N T v).IsHermitian :=
  Matrix.IsHermitian.ext fun a b =>
    inner_conj_symm (𝕜 := ℂ) (monomialOrbit T v a.val) (monomialOrbit T v b.val)

theorem orbitGram_inner (T : ContractionTuple d E) (v : E) (x y : Vectors d N) :
    star x ⬝ᵥ (orbitGram N T v) *ᵥ y = @inner ℂ E _ (orbitMap N T v x) (orbitMap N T v y) := by
  simp only [orbitMap_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, Matrix.mulVec, orbitGram, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem orbitGram_posSemidef (T : ContractionTuple d E) (v : E) :
    (orbitGram N T v).PosSemidef := by
  refine ⟨orbitGram_hermitian T v, fun x => ?_⟩
  rw [orbitGram_inner, inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
  positivity

/-- The orbit of a unit vector under a jointly nilpotent tuple is feasible. -/
theorem orbitGram_feasible (T : ContractionTuple d E) (v : E)
    (hv : ‖v‖ = 1) (hT : MonomialNilpotent T N) :
    IsFeasibleGram (orbitGram N T v) := by
  refine ⟨orbitGram_posSemidef T v, ?_, fun i => ?_⟩
  · simp [orbitGram, constantIndex, inner_self_eq_norm_sq_to_K, hv]
  · let S := shiftMatrix N i
    let G := orbitGram N T v
    refine ⟨(orbitGram_hermitian T v).sub
      (Matrix.isHermitian_conjTranspose_mul_mul S (orbitGram_hermitian T v)), fun x => ?_⟩
    change 0 ≤ star x ⬝ᵥ (G - Sᴴ * G * S) *ᵥ x
    have form : star x ⬝ᵥ (Sᴴ * G * S) *ᵥ x =
        star (S *ᵥ x) ⬝ᵥ G *ᵥ (S *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    dsimp only [G] at form ⊢
    rw [Matrix.sub_mulVec, dotProduct_sub, form, orbitGram_inner, orbitGram_inner]
    rw [show S *ᵥ x = vectorShift N i x from shiftMatrix_mulVec i x, orbitMap_shift T v hT,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have hle : ‖T.operator i (orbitMap N T v x)‖ ≤ ‖orbitMap N T v x‖ := by
      calc
        _ ≤ ‖T.operator i‖ * ‖orbitMap N T v x‖ := (T.operator i).le_opNorm _
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (T.contractive i) (norm_nonneg (orbitMap N T v x))
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle _)

private theorem evalHom_monomial_eq_smul (T : ContractionTuple d E)
    (a : Fin d →₀ ℕ) (c : ℂ) :
    evaluationHom T (MvPolynomial.monomial a c) =
      c • evaluationHom T (MvPolynomial.monomial a 1) := by
  have hc : MvPolynomial.C c * MvPolynomial.monomial a (1 : ℂ) =
      MvPolynomial.monomial a c := by rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [← hc, map_mul]
  change evaluationHom T (algebraMap ℂ (Polynomial d) c) *
    evaluationHom T (MvPolynomial.monomial a 1) = _
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private theorem orbitMap_polynomial (T : ContractionTuple d E) (v : E)
    (hT : MonomialNilpotent T N) (p : Polynomial d) :
    orbitMap N T v (polynomialVector N p) = evaluate p T v := by
  classical
  rw [← evaluationHom_eq_evaluate]
  have he : evaluationHom T p = ∑ m ∈ p.support,
      evaluationHom T (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [he, ContinuousLinearMap.sum_apply]
  simp only [polynomialVector, MvPolynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  let c := MvPolynomial.coeff m p
  have hm : asFinsupp (m : Exponent d) = m := Finsupp.equivFunOnFinite.symm_apply_apply m
  change orbitMap N T v (if h : degree (m : Exponent d) ≤ N
    then Pi.single ⟨(m : Exponent d), h⟩ c else 0) =
      evaluationHom T (MvPolynomial.monomial m c) v
  rw [evalHom_monomial_eq_smul, ContinuousLinearMap.smul_apply]
  by_cases h : degree (m : Exponent d) ≤ N
  · rw [dif_pos h, orbitMap_single]
    simp [monomialOrbit, hm]
  · rw [dif_neg h, map_zero, ← hm, hT _ (Nat.lt_of_not_ge h)]
    simp

theorem orbitGram_polynomial_energy (T : ContractionTuple d E) (v : E)
    (hT : MonomialNilpotent T N) (p : Polynomial d) :
    gramEnergy (orbitGram N T v) (polynomialVector N p) = ‖evaluate p T v‖ ^ 2 := by
  unfold gramEnergy
  rw [orbitGram_inner, orbitMap_polynomial T v hT]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- Every product of length greater than the cutoff vanishes. -/
def JointlyNilpotent (T : ContractionTuple d E) (N : ℕ) : Prop :=
  ∀ w : List (Fin d), N < w.length → (w.map T.operator).prod = 0

private theorem operatorWord_eq_monomial (T : ContractionTuple d E) (w : List (Fin d)) :
    (w.map T.operator).prod =
      evaluationHom T (MvPolynomial.monomial (asFinsupp (wordExponent w)) 1) := by
  induction w with
  | nil =>
    have h : asFinsupp (0 : Exponent d) = 0 := by ext i; simp
    simp [wordExponent, h, MvPolynomial.monomial_zero']
  | cons i w ih =>
    simp only [wordExponent, List.map_cons, List.prod_cons, List.sum_cons]
    change T.operator i * (w.map T.operator).prod =
      evaluationHom T (MvPolynomial.monomial
        (asFinsupp (coordinate i + wordExponent w)) 1)
    rw [ih, ← evaluationHom_X, ← map_mul]
    change evaluationHom T (MvPolynomial.monomial (Finsupp.single i 1) 1 *
      MvPolynomial.monomial (asFinsupp (wordExponent w)) 1) = _
    rw [MvPolynomial.monomial_mul, one_mul, asFinsupp_add, asFinsupp_coordinate]

theorem jointlyNilpotent_iff (T : ContractionTuple d E) :
    JointlyNilpotent T N ↔ MonomialNilpotent T N := by
  constructor
  · intro hT a ha
    let w := (List.ofFn fun i => List.replicate (a i) i).flatten
    have h : wordExponent w = a := by
      funext j
      simp only [wordExponent, w, List.map_flatten, List.sum_flatten, List.map_ofFn,
        Function.comp_def, List.map_replicate, List.sum_replicate, List.sum_ofFn,
        Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul]
      simp [coordinate, mul_ite, eq_comm]
    rw [← h, ← operatorWord_eq_monomial]
    exact hT w (by simpa only [← degree_wordExponent, h] using ha)
  · intro hT w hw
    rw [operatorWord_eq_monomial]
    apply hT
    simpa using hw

/-- Reverse realization of a nilpotent tuple's unit-vector polynomial moment. -/
theorem exists_feasibleGram_of_nilpotent (T : ContractionTuple d E) (v : E)
    (hv : ‖v‖ = 1) (hT : JointlyNilpotent T N) (p : Polynomial d) :
    ∃ G : Gram d N, IsFeasibleGram G ∧
      gramEnergy G (polynomialVector N p) = ‖evaluate p T v‖ ^ 2 := by
  have hn := (jointlyNilpotent_iff T).mp hT
  exact ⟨orbitGram N T v, orbitGram_feasible T v hv hn, orbitGram_polynomial_energy T v hn p⟩

end Tridisk.FiniteMoments
