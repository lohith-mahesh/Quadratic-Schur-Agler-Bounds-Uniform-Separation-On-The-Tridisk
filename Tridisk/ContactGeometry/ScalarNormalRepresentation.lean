import Tridisk.ContactGeometry.ContactNormalAtoms
import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.ContactGeometry.ConvexNormalSupport
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Scalar supporting normals are convex combinations of the phased
evaluations on their norming contact set. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial Module Set
open scoped ComplexConjugate

abbrev QuadraticRealNormal := TridiskQuadraticCoefficients →L[ℝ] ℝ

private noncomputable def continuousCoefficientProjection (i : Fin 10) :
    TridiskQuadraticCoefficients →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)

private noncomputable def normalMultiplier (w : (Fin 3 → ℂ) × ℂ) (i : Fin 10) : ℂ :=
  conj w.2 * ∏ j, w.1 j^quadraticExponent i j

/-- The real evaluation rotated by an independent output phase. -/
noncomputable def continuousPhasedAtom (w : (Fin 3 → ℂ) × ℂ) : QuadraticRealNormal :=
  ∑ i, ((normalMultiplier w i).re • (reCLM.comp (continuousCoefficientProjection i)) -
    (normalMultiplier w i).im • (imCLM.comp (continuousCoefficientProjection i)))

@[simp] theorem continuousPhasedAtom_apply (w : (Fin 3 → ℂ) × ℂ)
    (a : TridiskQuadraticCoefficients) :
    continuousPhasedAtom w a = (conj w.2 * contactCoeffEval w.1 a).re := by
  rw [contactCoeffEval_apply,quadraticCoefficientPolynomial_apply,map_sum,Finset.mul_sum,Complex.re_sum]
  simp only [continuousPhasedAtom,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    continuousCoefficientProjection,LinearMap.coe_toContinuousLinearMap',
    LinearMap.proj_apply,reCLM_apply,imCLM_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have hP : (∏ j,w.1 j^(quadraticExponentFinsupp i) j) =
      ∏ j,w.1 j^quadraticExponent i j := by simp [quadraticExponentFinsupp]
  rw [hP,show conj w.2*(a i*(∏ j,w.1 j^quadraticExponent i j)) =
      normalMultiplier w i*a i by unfold normalMultiplier; ring,Complex.mul_re]

theorem continuous_continuousPhasedAtom : Continuous continuousPhasedAtom := by
  unfold continuousPhasedAtom
  apply continuous_finset_sum
  intro i _
  have hh : Continuous (fun w : (Fin 3 → ℂ) × ℂ => normalMultiplier w i) := by
    unfold normalMultiplier
    exact (Complex.continuous_conj.comp continuous_snd).mul
      (continuous_finset_prod _ fun j _ => ((continuous_apply j).comp continuous_fst).pow _)
  exact ((Complex.continuous_re.comp hh).smul continuous_const).sub
    ((Complex.continuous_im.comp hh).smul continuous_const)

private def phasedParameterSet : Set ((Fin 3 → ℂ) × ℂ) :=
  Torus 3 ×ˢ {u | ‖u‖=1}

private theorem phasedParameterSet_isCompact : IsCompact phasedParameterSet := by
  have hT : IsCompact (Torus 3) := by
    convert isCompact_univ_pi (fun _ : Fin 3 => isCompact_sphere (0 : ℂ) 1) using 1
    ext z
    simp [Torus,Metric.mem_sphere,dist_zero_right]
  have hu : IsCompact {u : ℂ | ‖u‖=1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0:ℂ) (1:ℝ)
  exact hT.prod hu

private noncomputable def phasedAtomSet : Set QuadraticRealNormal :=
  continuousPhasedAtom '' phasedParameterSet

private theorem choose_alignment (a : ℂ) : ∃ u : ℂ, ‖u‖=1 ∧ (conj u*a).re=‖a‖ := by
  refine ⟨conj (aligningPhase a),by simp [aligningPhase_unit],?_⟩
  rw [Complex.conj_conj,mul_comm,mul_aligningPhase,Complex.ofReal_re]

private theorem phasedAtom_value_le_one {p : TridiskQuadraticCoefficients}
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1) {L : QuadraticRealNormal}
    (hL : L∈phasedAtomSet) : L p≤1 := by
  obtain ⟨w,hw,rfl⟩ := hL
  have hu : ‖w.2‖=1 := hw.2
  rw [continuousPhasedAtom_apply]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj,hu,one_mul,contactCoeffEval_apply]
  exact torus_eval_le_one_of_polydisk hp ⟨w.1,hw.1⟩

private theorem phasedAtom_eq_contact_of_norming {p : TridiskQuadraticCoefficients}
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1) {L : QuadraticRealNormal}
    (hL : L∈phasedAtomSet) (h1 : L p=1) :
    L.toLinearMap∈Set.range (contactNormalAtom p) := by
  obtain ⟨w,hw,rfl⟩ := hL
  let A := contactCoeffEval w.1 p
  have hu : ‖w.2‖=1 := hw.2
  have hA : ‖A‖≤1 := by
    rw [show A=eval w.1 (quadraticCoefficientPolynomial p) from contactCoeffEval_apply _ _]
    exact torus_eval_le_one_of_polydisk hp ⟨w.1,hw.1⟩
  have hRe : (conj w.2*A).re=1 := by simpa only [continuousPhasedAtom_apply] using h1
  have hn : ‖conj w.2*A‖=‖A‖ := by rw [norm_mul,Complex.norm_conj,hu,one_mul]
  have hNorm := (Complex.re_le_norm (conj w.2*A))
  rw [hRe,hn] at hNorm
  have hEq : ‖A‖=1 := le_antisymm hA hNorm
  have hc : conj w.2*A=1 := by
    have hsq : ‖conj w.2*A‖^2=1 := by rw [hn,hEq,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply,hRe] at hsq
    have hmul : (conj w.2*A).im*(conj w.2*A).im=0 := by linarith only [hsq]
    have him : (conj w.2*A).im=0 := (mul_eq_zero.mp hmul).elim id id
    exact Complex.ext (by simpa using hRe) (by simpa using him)
  have hW : w.2*conj w.2=1 := by rw [mul_conj,← Complex.sq_norm,hu,one_pow,ofReal_one]
  have hPhase : A=w.2 := calc
    _ = (w.2*conj w.2)*A := by rw [hW,one_mul]
    _ = _ := by rw [mul_assoc,hc,mul_one]
  let z : TorusContact (quadraticCoefficientPolynomial p) := ⟨⟨w.1,hw.1⟩,by
    simpa only [contactCoeffEval_apply] using hEq⟩
  refine ⟨z,LinearMap.ext fun a => ?_⟩
  rw [contactNormalAtom_apply]
  change (conj A*contactCoeffEval w.1 a).re=continuousPhasedAtom w a
  rw [hPhase,continuousPhasedAtom_apply]

private theorem continuousNormal_mem_convexHull_phasedAtomSet (N : QuadraticRealNormal)
    (hDom : ∀ a, N a≤(polydiskNorm (quadraticCoefficientPolynomial a)).toReal) :
    N∈convexHull ℝ phasedAtomSet := by
  have hS := phasedParameterSet_isCompact.image continuous_continuousPhasedAtom
  refine continuousNormal_mem_convexHull_of_eval_le phasedAtomSet
    (isCompact_finiteDimensional_convexHull hS).isClosed N fun a => ?_
  obtain ⟨z,hz⟩ := exists_torus_norming_point (quadraticCoefficientPolynomial a)
  rw [← polydiskNorm_eq_torusNorm] at hz
  have hBound := hDom a
  rw [hz,ENNReal.toReal_ofReal (norm_nonneg _)] at hBound
  obtain ⟨u,hu,hU⟩ := choose_alignment (contactCoeffEval z.val a)
  refine ⟨continuousPhasedAtom (z.val,u),⟨(z.val,u),⟨z.property,hu⟩,rfl⟩,?_⟩
  rw [continuousPhasedAtom_apply,hU,contactCoeffEval_apply]
  exact hBound

/-- A real normal dominated by the scalar norm and attaining one on the
normalized base polynomial is supported by its actual torus contacts. -/
theorem scalarSupportingNormal_mem_contactConvexHull (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1)
    (N : QuadraticRealNormal) (hN : N p=1)
    (hDom : ∀ a, N a≤(polydiskNorm (quadraticCoefficientPolynomial a)).toReal) :
    N.toLinearMap∈convexHull ℝ (Set.range (contactNormalAtom p)) := by
  let e : QuadraticRealNormal →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ p).toLinearMap
  have hFace : N∈convexHull ℝ {L ∈ phasedAtomSet | e L=1} :=
    convexHull_normalized_support e (fun _ hL => phasedAtom_value_le_one hp hL)
      (continuousNormal_mem_convexHull_phasedAtomSet N hDom) hN
  let forget : QuadraticRealNormal →ₗ[ℝ] Module.Dual ℝ TridiskQuadraticCoefficients :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := TridiskQuadraticCoefficients) (F' := ℝ)).symm
  have hImg : forget N∈forget '' convexHull ℝ {L ∈ phasedAtomSet | e L=1} :=
    ⟨N,hFace,rfl⟩
  rw [forget.image_convexHull] at hImg
  exact convexHull_mono (by
    rintro _ ⟨L,⟨hL,hLp⟩,rfl⟩
    exact phasedAtom_eq_contact_of_norming hp hL hLp) hImg

end Tridisk.ContactGeometry
