import Tridisk.ContactGeometry.OrdinaryChartComponents
import Tridisk.ContactGeometry.LocalOrbitNeighborhood
import Tridisk.ContactGeometry.OrdinaryOrbitNeighborhood

/-! # Pullback of a raw coefficient neighborhood -/

namespace Tridisk.ContactGeometry

open FiniteMoments MvPolynomial Set
open scoped ENNReal Topology

private abbrev RawQuadraticData := ℂ × (Fin 3 → ℂ) × Matrix (Fin 3) (Fin 3) ℂ

private noncomputable def rawChartData (x : OrdinaryChart) : RawQuadraticData :=
  (ordinaryConstantCoeff x, ordinaryLinearCoeffs x, ordinaryQuadraticMatrix x)

private noncomputable def rawEquilateralData : RawQuadraticData :=
  (0, 0, symmetricCoefficients (alpha : ℂ) (-1))

private noncomputable def rawDataPolynomial (p : RawQuadraticData) : Polynomial 3 :=
  C p.1 + linearComponent p.2.1 + quadraticPolynomial p.2.2

private theorem continuous_rawChartData : Continuous rawChartData :=
  continuous_ordinaryConstantCoeff.prodMk
    (continuous_ordinaryLinearCoeffs.prodMk continuous_ordinaryQuadraticMatrix)

private theorem rawChartData_equilateral : rawChartData rawEquilateralChart = rawEquilateralData := by
  have hA : Matrix.IsSymm (symmetricCoefficients (alpha : ℂ) (-1)) := by
    ext i j
    simp [symmetricCoefficients, Matrix.transpose_apply, eq_comm]
  have hq : chartPoly rawEquilateralChart = C 0 + linearComponent 0 +
      quadraticPolynomial (symmetricCoefficients (alpha : ℂ) (-1)) := by
    rw [rawEquilateralChart_decode]
    simp [linearComponent, equilateralPolynomial]
  obtain ⟨hc, hl, hq⟩ := ordinaryComponents_eq_of_chartPoly_eq
    rawEquilateralChart 0 0 _ hA hq
  simp only [rawChartData, rawEquilateralData, hc, hl, hq]

private theorem ordinaryLinearCoeffs_ne_zero_of_norm_pos (x : OrdinaryChart)
    (hx : 0 < linearChartNorm x) : ordinaryLinearCoeffs x ≠ 0 := by
  intro h
  simp [linearChartNorm, scalarChartNorm, chartPoly_degreeMask_eq_homogeneousComponent,
    homogeneousComponent_one_chartPoly, h, linearComponent, torusNorm] at hx

/-- A neighborhood estimate in constant/linear/matrix coordinates yields
a strict-ratio neighborhood of the scalar-normalized equilateral orbit. -/
theorem localOrbit_from_eventually_rawData
    (hRaw : ∀ᶠ p : RawQuadraticData in 𝓝 rawEquilateralData,
      p.2.2.IsSymm → p.2.1 ≠ 0 →
        pinnedNorm 2 (rawDataPolynomial p) <
          ENNReal.ofReal gamma * polydiskNorm (rawDataPolynomial p)) :
    ∃ W : Set OrdinaryChart, IsOpen W ∧
      (∀ x, scalarChartNorm x = 1 → IsEquilateralOrbit (chartPoly x) → x ∈ W) ∧
      (∀ x, scalarChartNorm x = 1 → x ∈ W → 0 < linearChartNorm x →
        pinnedChartNorm x < gamma) := by
  have ht : Filter.Tendsto rawChartData (𝓝 rawEquilateralChart) (𝓝 rawEquilateralData) := by
    rw [← rawChartData_equilateral]
    exact continuous_rawChartData.continuousAt
  have hChart : ∀ᶠ x in 𝓝 rawEquilateralChart, 0 < linearChartNorm x →
      pinnedNorm 2 (chartPoly x) < ENNReal.ofReal gamma * polydiskNorm (chartPoly x) := by
    filter_upwards [ht.eventually hRaw] with x hx hl
    have h := hx (ordinaryQuadraticMatrix_isSymm x)
      (ordinaryLinearCoeffs_ne_zero_of_norm_pos x hl)
    have he : rawDataPolynomial (rawChartData x) = chartPoly x := (chartPoly_components x).symm
    rw [he] at h
    exact h
  obtain ⟨U,hU,hopen,hq⟩ := mem_nhds_iff.mp hChart
  exact localOrbit_from_rawNeighborhood hopen hq fun x hx => hU hx

/-- Section 7.2: the checked strict local theorem supplies the open orbit
neighborhood. Only the prior homogeneous sharp theorem is needed here. -/
theorem smallLinear_of_homogeneousSharp (hHom : HomogeneousSharpIngredients) :
    ∃ η > 0, ∀ p : Polynomial 3, p.totalDegree ≤ 2 → polydiskNorm p = 1 →
      0 < (polydiskNorm (homogeneousComponent 1 p)).toReal →
      (polydiskNorm (homogeneousComponent 1 p)).toReal ≤ η →
      pinnedNorm 2 p < ENNReal.ofReal gamma := by
  obtain ⟨W,hW,hOrbit,hLocal⟩ :=
    localOrbit_from_eventually_rawData eventually_pinned_strict_near_equilateral
  exact uniform_polynomial_smallLinear hHom hW hOrbit hLocal

end Tridisk.ContactGeometry

