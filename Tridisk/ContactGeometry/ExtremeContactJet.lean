import Tridisk.ContactGeometry.ContactPerturbation
import Tridisk.ContactGeometry.QuadraticCoefficientSpace
import Tridisk.Foundations.TorusMaximum
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The linear real contact constraints for a quadratic perturbation. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Complex Filter Set
open scoped Topology ComplexConjugate

abbrev TorusContact (p : Polynomial 3) :=
  {z : Torus 3 // ‖eval z.val p‖=1}

private theorem compact_torus : CompactSpace (Torus 3) := by
  apply isCompact_iff_compactSpace.mp
  convert isCompact_univ_pi (fun _ : Fin 3 => isCompact_sphere (0 : ℂ) 1) using 1
  ext z
  simp [Torus, Metric.mem_sphere, dist_zero_right]

/-- Differentiating the torus coordinate (z_j e^{i\theta_j}) at zero
acts on the polynomial by (i X_j \partial_j). -/
noncomputable def angularDerivative (j : Fin 3) : Polynomial 3 →ₗ[ℂ] Polynomial 3 :=
  (LinearMap.mulLeft ℂ (C I * X j)).comp (pderiv j).toLinearMap

private noncomputable def coefficientEval (z : Fin 3 → ℂ) :
    TridiskQuadraticCoefficients →ₗ[ℂ] ℂ :=
  (aeval z).toLinearMap.comp quadraticCoefficientPolynomial

private noncomputable def directionalCoefficientEval (p : Polynomial 3) (z : Fin 3 → ℂ)
    (j : Fin 3) : TridiskQuadraticCoefficients →ₗ[ℂ] ℂ :=
  (LinearMap.mulLeft ℂ (conj (eval z p))).comp
    ((aeval z).toLinearMap.comp ((angularDerivative j).comp quadraticCoefficientPolynomial))

/-- The five real linear constraints at a contact: the real and imaginary
values of the perturbation, then the three first angular real jets. The term
involving the derivative of (p) drops out when the first two jets vanish. -/
noncomputable def contactFiveJetAt (p : Polynomial 3) (z : Fin 3 → ℂ) :
    TridiskQuadraticCoefficients →ₗ[ℝ] (Fin 5 → ℝ) :=
  LinearMap.pi (Fin.cases
    (reLm.comp ((coefficientEval z).restrictScalars ℝ))
    (Fin.cases (imLm.comp ((coefficientEval z).restrictScalars ℝ))
      (fun j => reLm.comp ((directionalCoefficientEval p z j).restrictScalars ℝ))))

/-- Combined real five-jet map at all the contacts of a scalar polynomial. -/
noncomputable def contactFiveJet (p : Polynomial 3) :
    TridiskQuadraticCoefficients →ₗ[ℝ] (TorusContact p → Fin 5 → ℝ) :=
  LinearMap.pi fun z => contactFiveJetAt p z.val.val

/-- A zero five-jet has zero contact value and zero real angular
derivative after multiplication by the conjugate of the base value. -/
theorem contactFiveJet_zero_constraints {p : Polynomial 3}
    {a : TridiskQuadraticCoefficients} (ha : contactFiveJet p a=0) (z : TorusContact p) :
    let h := quadraticCoefficientPolynomial a
    eval z.val.val h=0 ∧ ∀ j : Fin 3,
      (conj (eval z.val.val p)*eval z.val.val (angularDerivative j h)).re=0 := by
  have hz := congrFun ha z
  have hr := congrFun hz (0:Fin 5)
  have hi := congrFun hz (1:Fin 5)
  have hre : (eval z.val.val (quadraticCoefficientPolynomial a)).re=0 := by
    simpa [contactFiveJet,contactFiveJetAt,coefficientEval,aeval_eq_eval₂Hom] using hr
  have him : (eval z.val.val (quadraticCoefficientPolynomial a)).im=0 := by
    simpa [contactFiveJet,contactFiveJetAt,coefficientEval,aeval_eq_eval₂Hom] using hi
  refine ⟨Complex.ext (by simpa using hre) (by simpa using him),?_⟩
  intro j
  have hj := congrFun hz j.succ.succ
  simpa [contactFiveJet,contactFiveJetAt,directionalCoefficientEval,aeval_eq_eval₂Hom] using hj

/-- The no-nonzero-midpoint-perturbation definition of an extreme point
of the scalar quadratic unit ball. -/
def IsScalarQuadraticExtreme (p : Polynomial 3) : Prop :=
  p.totalDegree≤2 ∧ polydiskNorm p≤1 ∧
  ∀ (h : Polynomial 3) (ε : ℝ), h.totalDegree≤2 → 0<ε →
    polydiskNorm (p+(ε:ℂ)•h)≤1 → polydiskNorm (p+((-ε:ℝ):ℂ)•h)≤1 → h=0

private theorem eval_smul_complex (z : Fin 3 → ℂ) (h : Polynomial 3) (t : ℂ) :
    eval z (t • h) = t * eval z h := by
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private theorem polydisk_le_of_torus {p : Polynomial 3}
    (h : ∀ z : Torus 3, ‖eval z.val p‖≤1) : polydiskNorm p≤1 := by
  rw [polydiskNorm_eq_torusNorm]
  apply iSup_le
  intro z
  simpa using (ENNReal.ofReal_le_ofReal (h z))

theorem torus_eval_le_one_of_polydisk {p : Polynomial 3} (h : polydiskNorm p≤1)
    (z : Torus 3) : ‖eval z.val p‖≤1 := by
  have H : ENNReal.ofReal ‖eval z.val p‖ ≤ 1 :=
    (le_iSup (fun y : Torus 3 => ENNReal.ofReal ‖eval y.val p‖) z).trans
      ((torusNorm_le_polydiskNorm p).trans h)
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using H)

/-- Local domination at every unit contact makes the five-jet map injective
at an extreme scalar quadratic. This isolates the compactness and extremality
part of the nondegenerate-contact argument from the angular Taylor step. -/
theorem contactFiveJet_injective_of_local_domination {p : Polynomial 3}
    (hExtreme : IsScalarQuadraticExtreme p)
    (hLocal : ∀ (a : TridiskQuadraticCoefficients), contactFiveJet p a=0 →
      ∀ z : TorusContact p, ∃ C : ℝ, 0<C ∧ ∀ᶠ y : Torus 3 in 𝓝 z.val,
        contactPerturbationCost (eval y.val p) (eval y.val (quadraticCoefficientPolynomial a)) ≤
          C*contactSlack (eval y.val p)) :
    Function.Injective (contactFiveJet p) := by
  letI : CompactSpace (Torus 3) := compact_torus
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let h := quadraticCoefficientPolynomial a
  obtain ⟨ε,hε,hBounds⟩ := exists_twoSided_contact_perturbation
    (fun z : Torus 3 => eval z.val p) (fun z => eval z.val h)
    ((continuous_scalar_eval p).comp continuous_subtype_val)
    ((continuous_scalar_eval h).comp continuous_subtype_val)
    (torus_eval_le_one_of_polydisk hExtreme.2.1)
    (fun z hz => hLocal a ha ⟨z,hz⟩)
  have hh : h=0 := hExtreme.2.2 h ε (quadraticCoefficientPolynomial_degree a) hε
    (polydisk_le_of_torus (fun z => by
      simpa only [map_add,eval_smul_complex] using (hBounds z).1))
    (polydisk_le_of_torus (fun z => by
      simpa only [map_add,eval_smul_complex] using (hBounds z).2))
  exact quadraticCoefficientPolynomial_inj (by simpa [h] using hh)

/-- A finite contact set satisfying the local domination hypothesis at an
extreme point contains at least four contacts. -/
theorem four_torus_contacts_of_local_domination {p : Polynomial 3}
    [Fintype (TorusContact p)] (hExtreme : IsScalarQuadraticExtreme p)
    (hLocal : ∀ (a : TridiskQuadraticCoefficients), contactFiveJet p a=0 →
      ∀ z : TorusContact p, ∃ C : ℝ, 0<C ∧ ∀ᶠ y : Torus 3 in 𝓝 z.val,
        contactPerturbationCost (eval y.val p) (eval y.val (quadraticCoefficientPolynomial a)) ≤
          C*contactSlack (eval y.val p)) :
    4≤Fintype.card (TorusContact p) :=
  four_contacts_of_injective_fiveJet _ (contactFiveJet_injective_of_local_domination hExtreme hLocal)

/-- A compact contact set is finite if every contact is locally isolated. -/
theorem finite_torusContacts_of_isolated (p : Polynomial 3)
    (hIso : ∀ z : TorusContact p, ∀ᶠ y : Torus 3 in 𝓝 z.val,
      ‖eval y.val p‖=1 → y=z.val) : Finite (TorusContact p) := by
  letI : CompactSpace (Torus 3) := compact_torus
  have hSet : IsClosed {y : Torus 3 | ‖eval y.val p‖=1} :=
    isClosed_eq ((continuous_scalar_eval p).norm.comp continuous_subtype_val) continuous_const
  letI : CompactSpace (TorusContact p) := isCompact_iff_compactSpace.mp hSet.isCompact
  letI : DiscreteTopology (TorusContact p) := by
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro z
    have hz : Tendsto (Subtype.val : TorusContact p → Torus 3) (𝓝 z) (𝓝 z.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hz.eventually (hIso z)] with y hy
    exact Set.mem_singleton_iff.mpr (Subtype.ext (hy y.property))
  exact finite_of_compact_of_discrete

/-- With isolated contacts, the dimension bound uses the intrinsic finite
cardinality; no enumeration or chosen order is needed. -/
theorem four_isolated_torus_contacts_of_local_domination {p : Polynomial 3}
    (hExtreme : IsScalarQuadraticExtreme p)
    (hIso : ∀ z : TorusContact p, ∀ᶠ y : Torus 3 in 𝓝 z.val,
      ‖eval y.val p‖=1 → y=z.val)
    (hLocal : ∀ (a : TridiskQuadraticCoefficients), contactFiveJet p a=0 →
      ∀ z : TorusContact p, ∃ C : ℝ, 0<C ∧ ∀ᶠ y : Torus 3 in 𝓝 z.val,
        contactPerturbationCost (eval y.val p) (eval y.val (quadraticCoefficientPolynomial a)) ≤
          C*contactSlack (eval y.val p)) :
    4≤Nat.card (TorusContact p) := by
  letI : Finite (TorusContact p) := finite_torusContacts_of_isolated p hIso
  letI : Fintype (TorusContact p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact four_torus_contacts_of_local_domination hExtreme hLocal

end Tridisk.ContactGeometry
