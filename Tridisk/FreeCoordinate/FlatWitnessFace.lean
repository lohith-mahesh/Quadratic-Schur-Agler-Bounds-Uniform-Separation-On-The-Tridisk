import Tridisk.FreeCoordinate.FlatAngularWitness
import Tridisk.FreeCoordinate.FlatPatchCharts
import Tridisk.FreeCoordinate.QuadraticTorusContactFace

/-! The exact even flat witness lies in the scalar quadratic unit ball
and feeds the compact extreme-face argument once the exterior is certified. -/

namespace Tridisk.FreeCoordinate

open Complex MvPolynomial ContactGeometry FiniteMoments
open Certificates.BernsteinCube

theorem flatNormalized_degree : flatNormalizedPolynomial.totalDegree ≤ 2 := by
  have hC (c : ℂ) : (C c : Polynomial 3).totalDegree ≤ 2 := by simp
  have hX (i : Fin 3) : (X i : Polynomial 3).totalDegree ≤ 2 := by simp
  have hsq (i : Fin 3) : ((X i : Polynomial 3)^2).totalDegree ≤ 2 := by simp
  have hprod (i j : Fin 3) : ((X i : Polynomial 3)*X j).totalDegree ≤ 2 := by
    apply (totalDegree_mul _ _).trans
    simp
  have hs (c : ℂ) {p : Polynomial 3} (hp : p.totalDegree ≤ 2) :
      (C c*p).totalDegree ≤ 2 := by
    apply (totalDegree_mul _ _).trans
    simpa using hp
  have ha {p q : Polynomial 3} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p+q).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le hp hq)
  have hd {p q : Polynomial 3} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p-q).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le hp hq)
  unfold flatNormalizedPolynomial
  have h01 := ha (hC 167) (hs 407 (ha (hX 0) (hX 1)))
  have h02 := ha h01 (hs 111 (ha (hsq 0) (hsq 1)))
  have h03 := ha h02 (hs (flatParameter : ℂ) (hsq 2))
  have h04 := hd h03 (hs 225 (hprod 0 1))
  have h05 := hd h04 (hs 180 (hprod 0 2))
  exact hs _ (ha h05 (hs 180 (hprod 1 2)))

theorem flatNormalized_bound_of_torus_bound
    (hbound : ∀ x y z : ℂ, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ))
    (z : Torus 3) : ‖eval z.val flatNormalizedPolynomial‖ ≤ 1 := by
  have h := hbound (-z.val 0) (-z.val 1) (z.val 2)
    (by rw [norm_neg,z.property 0]) (by rw [norm_neg,z.property 1]) (z.property 2)
  rw [flatPinned_eq_signed, norm_mul, Complex.norm_ofNat] at h
  have hscale : (flatScaledValue : ℝ) = 21972823 * flatNormalizingFactor := by
    norm_num [flatScaledValue,flatNormalizingFactor,flatParameter]
  rw [hscale] at h
  rw [flatNormalized_eval,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos flatNormalizingFactor_pos]
  apply (div_le_one flatNormalizingFactor_pos).2
  linarith only [h]

noncomputable def flatOrdinaryChart : OrdinaryChart := polynomialVector 2 flatNormalizedPolynomial

noncomputable def flatContactPoint : Torus 3 := ⟨fun _ => 1, fun _ => norm_one⟩

theorem flatChartPoly_eq : chartPoly flatOrdinaryChart = flatNormalizedPolynomial :=
  chartPoly_chart _ flatNormalized_degree

theorem flatWitness_extreme_argmax_of_torus_bound
    (hbound : ∀ x y z : ℂ, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ))
    (L : OrdinaryChart →L[ℝ] ℝ) :
    ∃ q ∈ ({x : OrdinaryChart | scalarChartNorm x ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      q ∈ torusFlatFace ordinaryChartExponents flatContactPoint flatNullDirection flatOrdinaryChart ∧
        ∀ y ∈ torusFlatFace ordinaryChartExponents flatContactPoint flatNullDirection flatOrdinaryChart,
          L y ≤ L q := by
  apply exists_quadraticTorusFlatFace_extreme_argmax
  · obtain ⟨z,hz⟩ := exists_torus_norming_point (chartPoly flatOrdinaryChart)
    rw [scalarChartNorm,hz,ENNReal.toReal_ofReal (norm_nonneg _),flatChartPoly_eq]
    exact flatNormalized_bound_of_torus_bound hbound z
  · rw [flatChartPoly_eq]
    change ‖eval (fun _ => 1) flatNormalizedPolynomial‖ = 1
    rw [flatNormalized_at_ones,norm_one]
  · rw [flatChartPoly_eq]
    exact flatNormalized_hessian_null

end Tridisk.FreeCoordinate
