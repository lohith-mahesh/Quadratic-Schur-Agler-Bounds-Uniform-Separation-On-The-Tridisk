import Tridisk.ContactGeometry.ContactPhaseTangents
import Tridisk.ContactGeometry.ExtremeContactJet
import Tridisk.ContactGeometry.TorusContactChart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Phased evaluations at a scalar norming point annihilate output and
coordinate phase tangents. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Complex Set
open scoped ComplexConjugate

/-- Coefficient-space version of polynomial evaluation. -/
noncomputable def contactCoeffEval (z : Fin 3 → ℂ) :
    TridiskQuadraticCoefficients →ₗ[ℂ] ℂ :=
  (aeval z).toLinearMap.comp quadraticCoefficientPolynomial

@[simp] theorem contactCoeffEval_apply (z : Fin 3 → ℂ) (p : TridiskQuadraticCoefficients) :
    contactCoeffEval z p = eval z (quadraticCoefficientPolynomial p) := by
  simp [contactCoeffEval,aeval_eq_eval₂Hom]

/-- Real functional corresponding to the phased evaluation at a contact. -/
noncomputable def contactNormalAtom (p : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) :
    Module.Dual ℝ TridiskQuadraticCoefficients :=
  reLm.comp (((LinearMap.mulLeft ℂ (conj (contactCoeffEval z.val.val p))).comp
    (contactCoeffEval z.val.val)).restrictScalars ℝ)

@[simp] theorem contactNormalAtom_apply (p a : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) :
    contactNormalAtom p z a =
      (conj (contactCoeffEval z.val.val p)*contactCoeffEval z.val.val a).re := rfl

theorem contactNormalAtom_normalized (p : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) : contactNormalAtom p z p=1 := by
  rw [contactNormalAtom_apply,mul_comm,mul_conj,Complex.ofReal_re,← Complex.sq_norm,
    contactCoeffEval_apply,z.property,one_pow]

theorem contactNormalAtom_outputPhase (p : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) :
    contactNormalAtom p z (outputPhase p)=0 := by
  rw [contactNormalAtom_apply,show outputPhase p=I•p from rfl,map_smul,smul_eq_mul]
  let a := contactCoeffEval z.val.val p
  change (conj a*(I*a)).re=0
  rw [show conj a*(I*a)=I*(a*conj a) by ring,mul_conj]
  simp

private noncomputable def evalMonomial (z : Fin 3 → ℂ) (i : Fin 10) : ℂ :=
  ∏ k, z k^quadraticExponent i k

private theorem contactCoeffEval_sum (z : Fin 3 → ℂ) (a : TridiskQuadraticCoefficients) :
    contactCoeffEval z a = ∑ i, a i*evalMonomial z i := by
  rw [contactCoeffEval_apply,quadraticCoefficientPolynomial_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [evalMonomial,quadraticExponentFinsupp]

/-- The ordinary coefficient normal vector
(p(z)\overline{(z^\alpha)_{|\alpha|\le 2}}) represents the contact
functional under the real Hermitian pairing. -/
noncomputable def contactNormalVector (p : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) : TridiskQuadraticCoefficients :=
  fun i => contactCoeffEval z.val.val p * conj (evalMonomial z.val.val i)

theorem contactNormalAtom_eq_realPairing (p a : TridiskQuadraticCoefficients)
    (z : TorusContact (quadraticCoefficientPolynomial p)) :
    contactNormalAtom p z a = (∑ i, conj (contactNormalVector p z i)*a i).re := by
  rw [contactNormalAtom_apply,contactCoeffEval_sum z.val.val a,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [contactNormalVector,map_mul,Complex.conj_conj]
  ring

private theorem evalMonomial_singleRotation (z : Torus 3) (j : Fin 3) (t : ℝ) (i : Fin 10) :
    evalMonomial (torusAngularChart z (Pi.single j t)).val i =
      evalMonomial z.val i * exp ((t:ℂ)*((quadraticExponent i j:ℂ)*I)) := by
  simp only [evalMonomial,torusAngularChart,mul_pow,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj]) (by simp)]
  rw [Pi.single_eq_same,← Complex.exp_nat_mul]
  congr 1
  ring

/-- Exact derivative of a scalar polynomial under a single-coordinate
phase rotation at zero. -/
theorem contactCoeffEval_hasDerivAt_coordinateRotation (p : TridiskQuadraticCoefficients)
    (z : Torus 3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => contactCoeffEval (torusAngularChart z (Pi.single j t)).val p)
      (contactCoeffEval z.val (coordinatePhaseTangent p j)) 0 := by
  have hFn : (fun t : ℝ => contactCoeffEval (torusAngularChart z (Pi.single j t)).val p) =
      fun t : ℝ => ∑ i, (p i*evalMonomial z.val i)*exp ((t:ℂ)*((quadraticExponent i j:ℂ)*I)) := by
    funext t
    rw [contactCoeffEval_sum]
    simp only [evalMonomial_singleRotation,mul_assoc]
  rw [hFn,contactCoeffEval_sum]
  apply HasDerivAt.sum
  intro i _
  let w := (quadraticExponent i j:ℂ)*I
  have h₁ : HasDerivAt (fun t : ℂ => t*w) w (0:ℂ) := by
    simpa using (hasDerivAt_id (0:ℂ)).mul_const w
  have h₂ := ((Complex.hasDerivAt_exp ((0:ℂ)*w)).comp (0:ℂ) h₁).const_mul
    (p i*evalMonomial z.val i)
  have h₃ := h₂.comp_ofReal (z := 0)
  convert h₃ using 1
  simp only [coordinatePhaseTangent,w,zero_mul,exp_zero,one_mul,Function.comp_apply]
  ring

/-- Each coordinate-phase derivative vanishes against the normalized
contact functional at a torus maximum. -/
theorem contactNormalAtom_coordinatePhase (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1)
    (z : TorusContact (quadraticCoefficientPolynomial p)) (j : Fin 3) :
    contactNormalAtom p z (coordinatePhaseTangent p j)=0 := by
  let f (t : ℝ) := contactCoeffEval (torusAngularChart z.val (Pi.single j t)).val p
  have hm (t : ℝ) : ‖f t‖^2≤‖f 0‖^2 := by
    have h0 : f 0=eval z.val.val (quadraticCoefficientPolynomial p) := by
      simp [f]
    rw [h0,z.property]
    have ht : ‖f t‖≤1 := by
      dsimp [f]
      rw [contactCoeffEval_apply]
      exact torus_eval_le_one_of_polydisk hp _
    simpa using (pow_le_pow_left₀ (norm_nonneg _) ht 2)
  have hDeriv := (contactCoeffEval_hasDerivAt_coordinateRotation p z.val j).norm_sq
  have hMax : IsLocalMax (fun t : ℝ => ‖f t‖^2) 0 := Filter.Eventually.of_forall hm
  have h := hMax.hasDerivAt_eq_zero hDeriv
  simp only [Pi.single_zero,torusAngularChart_zero,real_inner_eq_re_inner ℂ,
    RCLike.inner_apply'] at h
  change 2*(conj (contactCoeffEval z.val.val p)*
    contactCoeffEval z.val.val (coordinatePhaseTangent p j)).re=0 at h
  rw [contactNormalAtom_apply]
  linarith only [h]

end Tridisk.ContactGeometry
