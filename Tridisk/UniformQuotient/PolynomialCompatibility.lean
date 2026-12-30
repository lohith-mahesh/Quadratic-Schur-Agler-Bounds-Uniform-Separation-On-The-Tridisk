import Tridisk.UniformQuotient.ControlledBlocks
import Tridisk.UniformQuotient.BoundedHolomorphic
import Tridisk.Foundations.TorusMaximum
import Tridisk.Foundations.CoefficientBound

/-! # Polynomial compatibility for bounded holomorphic evaluation -/

open Filter Set
open scoped Topology ENNReal

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

private theorem analyticAt_eval (p : Polynomial d) (x : Coordinates d) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (analyticAt_const : AnalyticAt ℂ (fun _ ↦ a) x)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using
      hp.mul ((ContinuousLinearMap.proj i : Coordinates d →L[ℂ] ℂ).analyticAt x)

/-- A polynomial as a holomorphic function. -/
def polynomialRepresentative (p : Polynomial d) : HolomorphicPolydisk d :=
  ⟨fun z ↦ MvPolynomial.eval z p, fun x _ ↦ analyticAt_eval p x⟩

private def polynomialFormalSeries (p : Polynomial d) : FormalMultilinearSeries ℂ (Coordinates d) ℂ :=
  fun n ↦ normControlledBlock (MvPolynomial.homogeneousComponent n p)
    (MvPolynomial.homogeneousComponent_isHomogeneous n p)

private theorem polynomialFormalSeries_finite (p : Polynomial d) (n : ℕ) (hn : p.totalDegree < n) :
    polynomialFormalSeries p n = 0 := by
  have hz := MvPolynomial.homogeneousComponent_eq_zero (φ := p) n hn
  unfold polynomialFormalSeries normControlledBlock
  apply Finset.sum_eq_zero
  intro a _
  have hc : (MvPolynomial.homogeneousComponent n p).coeff a.val = 0 := by simp [hz]
  exact False.elim ((MvPolynomial.mem_support_iff.mp a.property) hc)

private theorem hasPolynomialFormalSeries (p : Polynomial d) :
    HasFPowerSeriesAt (polynomialRepresentative p) (polynomialFormalSeries p) 0 := by
  have hrad : (polynomialFormalSeries p).radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
    exact eventually_atTop.mpr ⟨p.totalDegree + 1, fun n hn ↦ polynomialFormalSeries_finite p n hn⟩
  refine ⟨1, hrad ▸ le_top, zero_lt_one, ?_⟩
  intro z _
  have h := hasSum_sum_of_ne_finset_zero (s := Finset.range (p.totalDegree + 1))
    (f := fun n ↦ polynomialFormalSeries p n (fun _ ↦ z)) (fun n hn ↦ by
      change polynomialFormalSeries p n (fun _ ↦ z) = 0
      rw [polynomialFormalSeries_finite p n (by simpa [Nat.succ_le_iff] using hn)]
      rfl)
  simp only [polynomialFormalSeries, normControlledBlock_diag, ← map_sum,
    MvPolynomial.sum_homogeneousComponent] at h
  simpa only [zero_add, polynomialFormalSeries, normControlledBlock_diag, polynomialRepresentative] using h

/-- The canonical Taylor blocks of a polynomial are its homogeneous components. -/
theorem taylorBlocks_polynomialRepresentative (p : Polynomial d) (n : ℕ) :
    taylorBlocks (polynomialRepresentative p) n = MvPolynomial.homogeneousComponent n p := by
  unfold taylorBlocks
  rw [powerSeriesBlocks_eq_of_hasFPowerSeriesAt (has_localTaylorSeries (polynomialRepresentative p))
    (hasPolynomialFormalSeries p) (Eventually.of_forall (fun _ ↦ rfl))]
  apply MvPolynomial.funext
  intro z
  simp only [eval_powerSeriesBlocks, polynomialFormalSeries, normControlledBlock_diag]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem evaluateHolomorphic_polynomialRepresentative (p : Polynomial d) (T : ContractionTuple d E) :
    evaluateHolomorphic (polynomialRepresentative p) T = evaluate p T := by
  unfold evaluateHolomorphic
  simp only [taylorBlocks_polynomialRepresentative, ← evaluationHom_eq_evaluate]
  rw [tsum_eq_sum (s := Finset.range (p.totalDegree + 1)) (fun n hn ↦ ?_), ← map_sum,
    MvPolynomial.sum_homogeneousComponent]
  have hlt : p.totalDegree < n := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr h)))
  exact (congrArg (evaluationHom T) (MvPolynomial.homogeneousComponent_eq_zero (φ := p) n hlt)).trans
    (map_zero (evaluationHom T))

private theorem polynomial_scalar_bound (p : Polynomial d) (z : OpenPolydisk d) :
    ‖polynomialRepresentative p z‖ ≤ (polydiskNorm p).toReal := by
  have htop : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  have h : ENNReal.ofReal ‖polynomialRepresentative p z‖ ≤ polydiskNorm p :=
    le_iSup (fun w : ClosedPolydisk d ↦ ENNReal.ofReal ‖MvPolynomial.eval w.val p‖)
      ⟨z.val, fun i ↦ (z.property i).le⟩
  rw [← ENNReal.ofReal_toReal htop] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

/-- A polynomial as an element of the supremum-norm holomorphic space. -/
def boundedPolynomial (p : Polynomial d) : BoundedHolomorphic d := by
  let f := polynomialRepresentative p
  let g : ContinuousMap (OpenPolydisk d) ℂ := ⟨fun z ↦ f z, f.analytic.continuousOn.restrict⟩
  refine ⟨BoundedContinuousFunction.mkOfBound g (2 * (polydiskNorm p).toReal)
    (fun x y ↦ (dist_le_norm_add_norm (f x) (f y)).trans ?_), ⟨f, fun _ ↦ rfl⟩⟩
  linarith [polynomial_scalar_bound p x, polynomial_scalar_bound p y]

@[simp] theorem boundedPolynomial_apply (p : Polynomial d) (z : OpenPolydisk d) :
    (boundedPolynomial p).val z = MvPolynomial.eval z.val p :=
  rfl

theorem norm_boundedPolynomial_le (p : Polynomial d) : ‖boundedPolynomial p‖ ≤ (polydiskNorm p).toReal :=
  (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr (fun z ↦ polynomial_scalar_bound p z)

theorem evaluate_boundedPolynomial (p : Polynomial d) (T : ContractionTuple d E) :
    evaluateHolomorphic (boundedPolynomial p).representative T = evaluate p T := by
  have he : EqOn (boundedPolynomial p).representative (polynomialRepresentative p) (OpenPolydisk d) :=
    fun z hz ↦ (boundedPolynomial p).representative_eq ⟨z, hz⟩
  have hb := taylorBlocks_congr he
  have hc : evaluateHolomorphic (boundedPolynomial p).representative T =
      evaluateHolomorphic (polynomialRepresentative p) T := by simp only [evaluateHolomorphic, hb]
  exact hc.trans (evaluateHolomorphic_polynomialRepresentative p T)

/-- Polynomials lie in the finite Schur–Agler subspace used for the quotient. -/
theorem boundedPolynomial_mem_finiteSchurAgler (p : Polynomial d) :
    boundedPolynomial p ∈ finiteSchurAgler d := by
  refine ⟨(schurAglerNorm p).toReal, ENNReal.toReal_nonneg, fun H _ _ _ T hT ↦ ?_⟩
  have h := evaluation_le_schurAglerNorm p T
  rw [← ENNReal.ofReal_toReal (schurAglerNorm_lt_top p).ne] at h
  simpa only [strictEvaluationLinear_apply, evaluate_boundedPolynomial] using
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

end
end Tridisk.UniformQuotient

