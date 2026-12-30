import Tridisk.ContactGeometry.SmallLinearBridge
import Tridisk.ContactGeometry.GaugeNorms
import Tridisk.Homogeneous.QuadraticLowerBound

/-! # Transporting a local coefficient neighborhood around the orbit -/

namespace Tridisk.ContactGeometry

open Set FiniteMoments MvPolynomial
open scoped ENNReal BigOperators

noncomputable def chartGauge (t : ℂ) (u : Fin 3 → ℂ) (x : OrdinaryChart) : OrdinaryChart :=
  fun a => (t * ∏ i, u i ^ a.val i) * x a

theorem continuous_chartGauge (t : ℂ) (u : Fin 3 → ℂ) : Continuous (chartGauge t u) :=
  continuous_pi fun a => continuous_const.mul (continuous_apply a)

private theorem gaugeWeight_inverse (t : ℂ) (u : Fin 3 → ℂ) (ht : t ≠ 0)
    (hu : ∀ i, u i ≠ 0) (a : OrdinaryCoefficient) :
    t⁻¹ * (∏ i, (u i)⁻¹ ^ a.val i) * (t * ∏ i, u i ^ a.val i) = 1 := by
  have h : (∏ i, u i ^ a.val i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hu i))
  rw [show (∏ i, (u i)⁻¹ ^ a.val i) = (∏ i, u i ^ a.val i)⁻¹ by
    simp only [inv_pow, ← Finset.prod_inv_distrib]]
  calc
    _ = (t⁻¹*t) * ((∏ i, u i ^ a.val i)⁻¹ * ∏ i, u i ^ a.val i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ht, inv_mul_cancel₀ h, one_mul]

noncomputable def chartGaugeHomeomorph (t : ℂ) (u : Fin 3 → ℂ)
    (ht : t ≠ 0) (hu : ∀ i, u i ≠ 0) : OrdinaryChart ≃ₜ OrdinaryChart where
  toFun := chartGauge t u
  invFun := chartGauge t⁻¹ (fun i => (u i)⁻¹)
  left_inv x := by
    funext a
    simp only [chartGauge, ← mul_assoc, gaugeWeight_inverse t u ht hu a, one_mul]
  right_inv x := by
    funext a
    have h := gaugeWeight_inverse t⁻¹ (fun i => (u i)⁻¹)
      (inv_ne_zero ht) (fun i => inv_ne_zero (hu i)) a
    simp only [inv_inv] at h
    simp only [chartGauge, ← mul_assoc, h, one_mul]
  continuous_toFun := continuous_chartGauge t u
  continuous_invFun := continuous_chartGauge _ _

theorem chartPoly_chartGauge (t : ℂ) (u : Fin 3 → ℂ) (x : OrdinaryChart) :
    chartPoly (chartGauge t u x) = t • coordinateScale u (chartPoly x) := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  have he : eval z.val (t • coordinateScale u (chartPoly x)) =
      t * eval (fun i => u i * z.val i) (chartPoly x) := by
    change (aeval z.val) (t • coordinateScale u (chartPoly x)) = _
    rw [map_smul]
    change t * eval z.val (coordinateScale u (chartPoly x)) = _
    rw [eval_coordinateScale]
  rw [he]
  simp only [chartPoly_apply, map_sum, eval_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [chartGauge, asFinsupp_apply, mul_pow, Finset.prod_mul_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem chartGauge_degreeMask_comm (t : ℂ) (u : Fin 3 → ℂ) (n : ℕ) (x : OrdinaryChart) :
    degreeMask n (chartGauge t u x) = chartGauge t u (degreeMask n x) := by
  funext a
  by_cases h : degree a.val = n <;> simp [degreeMask, chartGauge, h]

noncomputable def rawEquilateralChart : OrdinaryChart := polynomialVector 2 equilateralPolynomial

theorem rawEquilateralChart_decode : chartPoly rawEquilateralChart = equilateralPolynomial :=
  chartPoly_chart _ (quadraticPolynomial_totalDegree_le _)

private abbrev NonzeroAmplitude := {t : ℂ // t ≠ 0}
private abbrev CoordinatePhases := {u : Fin 3 → ℂ // ∀ i, ‖u i‖ = 1}

private theorem phases_nonzero (u : CoordinatePhases) (i : Fin 3) : u.val i ≠ 0 := by
  intro h
  have := u.property i
  simp [h] at this

private noncomputable def phaseHomeomorph (t : NonzeroAmplitude) (u : CoordinatePhases) :
    OrdinaryChart ≃ₜ OrdinaryChart :=
  chartGaugeHomeomorph t.val u.val t.property (phases_nonzero u)

/-- The union of all nonzero scaling and coordinate-phase images of an open
raw chart neighborhood. -/
def scaledOrbitNeighborhood (U : Set OrdinaryChart) : Set OrdinaryChart :=
  ⋃ (t : NonzeroAmplitude) (u : CoordinatePhases), phaseHomeomorph t u '' U

theorem isOpen_scaledOrbitNeighborhood {U : Set OrdinaryChart} (hU : IsOpen U) :
    IsOpen (scaledOrbitNeighborhood U) := by
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro u
  exact (phaseHomeomorph t u).isOpenMap _ hU

theorem equilateralOrbit_mem_scaledOrbitNeighborhood {U : Set OrdinaryChart}
    (hq : rawEquilateralChart ∈ U) (x : OrdinaryChart) (hx : IsEquilateralOrbit (chartPoly x)) :
    x ∈ scaledOrbitNeighborhood U := by
  obtain ⟨t,u,ht,hu,he⟩ := hx
  refine mem_iUnion.mpr ⟨⟨t,ht⟩, mem_iUnion.mpr ⟨⟨u,hu⟩, rawEquilateralChart,hq,?_⟩⟩
  change chartGauge t u rawEquilateralChart = x
  rw [← polynomialVector_chartPoly (chartGauge t u rawEquilateralChart),
    chartPoly_chartGauge, rawEquilateralChart_decode]
  have hPolynomial : t • coordinateScale u equilateralPolynomial = chartPoly x := by
    rw [he, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hPolynomial, polynomialVector_chartPoly]

private theorem linearChartNorm_chartGauge_pos (t : ℂ) (u : Fin 3 → ℂ) (x : OrdinaryChart)
    (hx : 0 < linearChartNorm (chartGauge t u x)) : 0 < linearChartNorm x := by
  by_contra! h
  have hz : linearChartNorm x = 0 := le_antisymm h (linearChartNorm_nonneg x)
  have hmask : degreeMask 1 (chartGauge t u x) = 0 := by
    rw [chartGauge_degreeMask_comm, linearChartNorm_zero x hz]
    funext a
    simp [chartGauge]
  have hnorm : linearChartNorm (chartGauge t u x) = 0 := by
    simp [linearChartNorm, hmask, scalarChartNorm, torusNorm]
  linarith

/-- An open raw coefficient neighborhood containing the equilateral chart,
on which positive linear terms give a strict ratio, yields precisely the
open-orbit hypothesis used by the compactness bridge. -/
theorem localOrbit_from_rawNeighborhood {U : Set OrdinaryChart}
    (hU : IsOpen U) (hq : rawEquilateralChart ∈ U)
    (hRaw : ∀ x ∈ U, 0 < linearChartNorm x →
      pinnedNorm 2 (chartPoly x) < ENNReal.ofReal gamma * polydiskNorm (chartPoly x)) :
    ∃ W : Set OrdinaryChart, IsOpen W ∧
      (∀ x, scalarChartNorm x = 1 → IsEquilateralOrbit (chartPoly x) → x ∈ W) ∧
      (∀ x, scalarChartNorm x = 1 → x ∈ W → 0 < linearChartNorm x →
        pinnedChartNorm x < gamma) := by
  refine ⟨scaledOrbitNeighborhood U, isOpen_scaledOrbitNeighborhood hU,
    fun x _ hx => equilateralOrbit_mem_scaledOrbitNeighborhood hq x hx, ?_⟩
  intro x hunit hx hlin
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  obtain ⟨u,y,hy,he⟩ := mem_iUnion.mp ht
  change chartGauge t.val u.val y = x at he
  have hypos : 0 < linearChartNorm y := linearChartNorm_chartGauge_pos _ _ _ (by rwa [he])
  have hg := (pinned_gauge_equivalence 2 (chartPoly y) u.val u.property
    t.val t.property (γ := ENNReal.ofReal gamma)).mpr (hRaw y hy hypos)
  rw [← chartPoly_chartGauge, he] at hg
  have hscalar : polydiskNorm (chartPoly x) = 1 := by
    rw [polydiskNorm_eq_torusNorm, ← ENNReal.ofReal_toReal (torusNorm_lt_top _).ne]
    change ENNReal.ofReal (scalarChartNorm x) = 1
    rw [hunit, ENNReal.ofReal_one]
  rw [hscalar, mul_one] at hg
  rw [← ENNReal.ofReal_toReal (pinnedNorm_ne_top 2 _)] at hg
  exact (ENNReal.ofReal_lt_ofReal_iff gamma_pos).mp hg

end Tridisk.ContactGeometry
