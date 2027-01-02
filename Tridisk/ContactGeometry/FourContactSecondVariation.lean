import Tridisk.ContactGeometry.FourContactAffineInterpolation
import Tridisk.ContactGeometry.FourContactSecondVariationCore
import Tridisk.ContactGeometry.FourContactAngularTaylor
import Tridisk.ContactGeometry.ContactNormalAtoms
import Tridisk.ContactGeometry.NondegenerateContactCount

namespace Tridisk.ContactGeometry

open MvPolynomial Complex Filter
open scoped Topology ComplexConjugate

private theorem secondVariation_compactTorus : CompactSpace (Torus 3) := by
  apply isCompact_iff_compactSpace.mp
  convert isCompact_univ_pi (fun _ : Fin 3 => isCompact_sphere (0 : ℂ) 1) using 1
  ext z
  simp [Torus,Metric.mem_sphere,dist_zero_right]

private theorem secondVariation_continuousChart (z : Torus 3) :
    Continuous (torusAngularChart z) := by
  unfold torusAngularChart
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact continuous_const.mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))

/-- The Hessian-inverse applied to the real cross-gradient, in angular
coordinates; the bilinear expression with this vector is gᵀH⁻¹g. -/
noncomputable def secondVariationHessianSolve (p h : Polynomial 3) (z : Torus 3)
    (hNeg : ∀ v ≠ 0, torusContactHessian p z.val v v < 0) : ContactAngles :=
  (LinearEquiv.ofBijective (secondVariationHessian p z) (secondVariationHessian_bijective p z hNeg)).symm
    (secondVariationCrossGradient p h z)

theorem secondVariationHessianSolve_spec (p h : Polynomial 3) (z : Torus 3)
    (hNeg : ∀ v ≠ 0, torusContactHessian p z.val v v < 0) :
    secondVariationHessian p z (secondVariationHessianSolve p h z hNeg) =
      secondVariationCrossGradient p h z :=
  (LinearEquiv.ofBijective (secondVariationHessian p z)
    (secondVariationHessian_bijective p z hNeg)).apply_symm_apply _

set_option maxHeartbeats 1500000 in
/-- The manuscript's exactly-four nondegenerate contact second variation
for a supporting quadratic energy. The Gram-specific theorem instantiates
B with the symmetric real part of the padded coefficient Gram form. -/
theorem fourContact_secondVariation
    (p h : TridiskQuadraticCoefficients)
    (B : TridiskQuadraticCoefficients →ₗ[ℝ] TridiskQuadraticCoefficients →ₗ[ℝ] ℝ)
    (hSymm : ∀ q r, B q r = B r q) (hM : 0 ≤ B p p)
    (hExtreme : IsScalarQuadraticExtreme (quadraticCoefficientPolynomial p))
    [Fintype (TorusContact (quadraticCoefficientPolynomial p))]
    (hFour : Fintype.card (TorusContact (quadraticCoefficientPolynomial p)) = 4)
    (hNeg : ∀ z : TorusContact (quadraticCoefficientPolynomial p), ∀ v ≠ 0,
      torusContactHessian (quadraticCoefficientPolynomial p) z.val.val v v < 0)
    (μ : TorusContact (quadraticCoefficientPolynomial p) → ℝ)
    (hMax : ∀ (q : TridiskQuadraticCoefficients) (A : ℝ), 1 ≤ A →
      (∀ z : Torus 3, ‖contactCoeffEval z.val q‖^2 ≤ A) → B q q ≤ B p p * A)
    (hSupport : ∀ q, B p q = B p p * ∑ a, μ a * contactNormalAtom p a q)
    (hTan : ∀ a, contactNormalAtom p a h = 0) :
    B h h ≤ B p p * ∑ a, μ a * (‖contactCoeffEval a.val.val h‖^2 -
      2 * secondVariationCrossGradient (quadraticCoefficientPolynomial p)
        (quadraticCoefficientPolynomial h) a.val
        (secondVariationHessianSolve (quadraticCoefficientPolynomial p)
          (quadraticCoefficientPolynomial h) a.val (hNeg a))) := by
  let P := quadraticCoefficientPolynomial p
  let Q := quadraticCoefficientPolynomial h
  let I := TorusContact P
  letI : CompactSpace (Torus 3) := secondVariation_compactTorus
  let ev : TridiskQuadraticCoefficients →ₗ[ℝ] (Torus 3 → ℂ) :=
    LinearMap.pi fun z => (contactCoeffEval z.val).restrictScalars ℝ
  let H (a : I) := secondVariationHessian P a.val
  let w (a : I) := secondVariationHessianSolve P Q a.val (hNeg a)
  have heval (a : TridiskQuadraticCoefficients) (z : Torus 3) :
      ev a z = contactCoeffEval z.val a := rfl
  have hHw (a : I) : H a (w a) = secondVariationCrossGradient P Q a.val :=
    secondVariationHessianSolve_spec P Q a.val (hNeg a)
  have hEq (a : I) : H a (w a) (w a) = secondVariationCrossGradient P Q a.val (w a) :=
    DFunLike.congr_fun (hHw a) (w a)
  have hJet := (nondegenerateContacts_count_and_fiveJet hExtreme hNeg).2
  have hInterp : Function.Surjective (fun q : TridiskQuadraticCoefficients => fun a : I => ev q a.val) := by
    intro f
    obtain ⟨k,hk,hval⟩ := exists_affine_interpolant_at_four_contacts hFour hJet f
    obtain ⟨a,ha⟩ := quadraticCoefficientPolynomial_surj_degreeTwo k (hk.trans (by decide))
    refine ⟨a,?_⟩
    funext z
    change ev a z.val = f z
    rw [heval,contactCoeffEval_apply,ha,hval]
  have hcont (q : TridiskQuadraticCoefficients) : Continuous (ev q) := by
    change Continuous (fun z : Torus 3 => ev q z)
    simpa only [heval,contactCoeffEval_apply] using
      (continuous_scalar_eval (quadraticCoefficientPolynomial q)).comp
        (continuous_subtype_val : Continuous (Subtype.val : Torus 3 → Fin 3 → ℂ))
  have hAtom (q : TridiskQuadraticCoefficients) (a : I) :
      contactRe (ev p a.val) (ev q a.val) = contactNormalAtom p a q := by
    rw [contactRe,heval,heval,contactNormalAtom_apply]
    exact congrArg Complex.re (mul_comm _ _)
  have hS : ∀ q, B p q = B p p * ∑ a : I, μ a * contactRe (ev p a.val) (ev q a.val) := by
    intro q
    simpa only [hAtom] using hSupport q
  have hT (a : I) : contactRe (ev p a.val) (ev h a.val) = 0 := by
    rw [hAtom]
    exact hTan a
  have h₀ (a : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:ContactAngles),
      ‖ev p (torusAngularChart a.val v)‖^2 ≤ 1 + H a v v / 2 + C*‖v‖^3 := by
    simpa only [H,heval,contactCoeffEval_apply] using
      secondVariation_hessian_remainder hExtreme.2.1 a
  have h₁ (a : I) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in 𝓝 (0:ContactAngles),
      |contactRe (ev p (torusAngularChart a.val v)) (ev h (torusAngularChart a.val v)) -
        H a (w a) v| ≤ D*‖v‖^2 := by
    rw [hHw a]
    have hn : (eval a.val.val Q * conj (eval a.val.val P)).re = 0 := by
      simpa [contactRe,heval,contactCoeffEval_apply,P,Q] using hT a
    simpa only [contactRe,heval,contactCoeffEval_apply,P,Q,hn,zero_add] using
      secondVariation_cross_remainder P Q a.val
  have hr := supportingSecondVariation_of_contactCharts ev B hcont hSymm p h
    (fun a : I => a.val) μ
    (fun x => by simpa only [heval,contactCoeffEval_apply] using
      torus_eval_le_one_of_polydisk hExtreme.2.1 x)
    (fun a : I => by simpa only [heval,contactCoeffEval_apply] using a.property)
    (fun x hx => by exact ⟨⟨x,by simpa only [heval,contactCoeffEval_apply] using hx⟩,rfl⟩) hInterp hM
    (fun q A hA hAq => hMax q A hA (fun x => by simpa only [heval] using hAq x)) hS hT H w
    (fun a u v => by simpa only [H,secondVariationHessian_apply] using
      torusContactHessian_symm P a.val.val u v)
    (fun a => secondVariationHessian_uniform P a.val (hNeg a))
    (fun a => torusAngularChart a.val) (fun a => torusAngularDisplacement a.val)
    (fun a => torusAngularChart_zero a.val) (fun a => continuousAt_torusAngularDisplacement a.val)
    (fun a => torusAngularDisplacement_self a.val) (fun a => torusAngularChart_displacement a.val)
    (fun a => (secondVariation_continuousChart a.val).continuousAt) h₀ h₁
  simpa only [heval,hEq,P,Q,w] using hr

end Tridisk.ContactGeometry
