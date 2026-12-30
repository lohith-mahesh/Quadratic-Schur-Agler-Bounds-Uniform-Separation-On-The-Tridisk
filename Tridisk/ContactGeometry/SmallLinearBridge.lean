import Tridisk.ContactGeometry.OrdinaryChartCompactness
import Tridisk.ContactGeometry.SmallLinearCompactness
import Tridisk.ContactGeometry.EvenFaceNorm
import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.FiniteMoments.PinnedCorners
import Tridisk.Homogeneous.BalancedOrbit

/-! # The compactness bridge for the small-linear corollary

The only neighborhood assumption is strict local rigidity around the
equilateral orbit. There is no unrestricted sharpness hypothesis.
-/

namespace Tridisk.ContactGeometry

open FiniteMoments MvPolynomial
open scoped ENNReal

/-- The two homogeneous ingredients used by the zero-linear face. -/
def HomogeneousSharpIngredients : Prop :=
  (∀ q : Polynomial 3, q.IsHomogeneous 2 →
    schurAglerNorm q ≤ ENNReal.ofReal gamma * polydiskNorm q) ∧
  (∀ q : Polynomial 3, q.IsHomogeneous 2 → q ≠ 0 →
    schurAglerNorm q = ENNReal.ofReal gamma * polydiskNorm q → IsEquilateralOrbit q)

theorem zero_linear_face_rigid (hHom : HomogeneousSharpIngredients)
    (x : OrdinaryChart) (hx : scalarChartNorm x = 1) (hlin : linearChartNorm x = 0)
    (hγ : gamma ≤ pinnedChartNorm x) : IsEquilateralOrbit (chartPoly x) := by
  let c := x (constantIndex 3 2)
  let q := chartPoly (degreeMask 2 x)
  have hq : q.IsHomogeneous 2 := chartPoly_mask_homogeneous x 2
  have hsplit : chartPoly x = C c + q := by
    simpa only [c,q,linearChartNorm_zero x hlin, map_zero, add_zero] using chartPoly_degree_split x
  have htorus : torusNorm (chartPoly x) = 1 := by
    have hEq := ENNReal.ofReal_toReal (torusNorm_lt_top (chartPoly x)).ne
    change ENNReal.ofReal (scalarChartNorm x) = torusNorm (chartPoly x) at hEq
    rwa [hx, ENNReal.ofReal_one, eq_comm] at hEq
  have hsum : ‖c‖ + (torusNorm q).toReal = 1 := by
    have hEq := congrArg ENNReal.toReal (torusNorm_C_add_homogeneous c hq)
    rw [← hsplit, htorus, ENNReal.toReal_one,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (torusNorm_lt_top q).ne,
      ENNReal.toReal_ofReal (norm_nonneg c)] at hEq
    exact hEq.symm
  have hSAReal : (schurAglerNorm q).toReal ≤ gamma * (torusNorm q).toReal := by
    have hle := hHom.1 q hq
    rw [polydiskNorm_eq_torusNorm] at hle
    have hle' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (torusNorm_lt_top q).ne) hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal gamma_pos.le] using hle'
  have hb : pinnedChartNorm x ≤ ‖c‖ + gamma * (torusNorm q).toReal := by
    rw [pinnedChartNorm, hsplit]
    refine (pinnedNorm_toReal_add_le 2 (C c) q).trans ?_
    rw [pinnedNorm_C, pinnedNorm_two_eq_schurAglerNorm_of_homogeneous q hq,
      ENNReal.toReal_ofReal (norm_nonneg c)]
    exact add_le_add_left hSAReal _
  have hγ₁ : 1 < gamma := by linarith only [gamma_bounds.1]
  have hz : c = 0 := by
    by_contra hc
    have he :
        ‖c‖ + gamma * (torusNorm q).toReal = gamma - (gamma-1)*‖c‖ := by
      calc
        _ = gamma * (‖c‖ + (torusNorm q).toReal) - (gamma-1)*‖c‖ := by ring
        _ = _ := by rw [hsum, mul_one]
    rw [he] at hb
    linarith [mul_pos (sub_pos.mpr hγ₁) (norm_pos_iff.mpr hc)]
  have hqEq : chartPoly x = q := by simpa only [hz, map_zero, zero_add] using hsplit
  have hqT : polydiskNorm q = 1 := by rwa [polydiskNorm_eq_torusNorm, ← hqEq]
  have hq0 : q ≠ 0 := by
    intro h
    simp [h, polydiskNorm] at hqT
  have hsEq : schurAglerNorm q = ENNReal.ofReal gamma * polydiskNorm q := by
    apply le_antisymm (hHom.1 q hq)
    rw [hqT, mul_one, ← pinnedNorm_two_eq_schurAglerNorm_of_homogeneous q hq]
    have h := ENNReal.ofReal_le_ofReal hγ
    rwa [pinnedChartNorm, hqEq, ENNReal.ofReal_toReal (pinnedNorm_ne_top 2 q)] at h
  rw [hqEq]
  exact hHom.2 q hq hq0 hsEq

/-- Compactness turns strict local orbit control into a uniform exclusion for
all scalar-normalized polynomials with sufficiently small positive linear part. -/
theorem uniform_chart_smallLinear (hHom : HomogeneousSharpIngredients)
    {U : Set OrdinaryChart} (hU : IsOpen U)
    (hOrb : ∀ x, scalarChartNorm x = 1 → IsEquilateralOrbit (chartPoly x) → x ∈ U)
    (hLocal : ∀ x, scalarChartNorm x = 1 → x ∈ U → 0 < linearChartNorm x →
      pinnedChartNorm x < gamma) :
    ∃ η > 0, ∀ x, scalarChartNorm x = 1 → 0 < linearChartNorm x →
      linearChartNorm x ≤ η → pinnedChartNorm x < gamma := by
  apply uniform_small_positive scalarUnitOrdinaryChart_compact hU continuous_linearChartNorm
    continuous_pinnedChartNorm (fun x _ => linearChartNorm_nonneg x)
  · intro x hx hlin hγ
    exact hOrb x hx (zero_linear_face_rigid hHom x hx hlin hγ)
  · exact hLocal

/-- The chart version applies to every actual degree-at-most-two polynomial
with its usual scalar norm and homogeneous linear component. -/
theorem uniform_polynomial_smallLinear (hHom : HomogeneousSharpIngredients)
    {U : Set OrdinaryChart} (hU : IsOpen U)
    (hOrb : ∀ x, scalarChartNorm x = 1 → IsEquilateralOrbit (chartPoly x) → x ∈ U)
    (hLocal : ∀ x, scalarChartNorm x = 1 → x ∈ U → 0 < linearChartNorm x →
      pinnedChartNorm x < gamma) :
    ∃ η > 0, ∀ p : Polynomial 3, p.totalDegree ≤ 2 → polydiskNorm p = 1 →
      0 < (polydiskNorm (homogeneousComponent 1 p)).toReal →
      (polydiskNorm (homogeneousComponent 1 p)).toReal ≤ η →
      pinnedNorm 2 p < ENNReal.ofReal gamma := by
  obtain ⟨η, hη, hUnif⟩ := uniform_chart_smallLinear hHom hU hOrb hLocal
  refine ⟨η,hη,fun p hp hnorm hpos hle => ?_⟩
  let x := polynomialVector 2 p
  have hx : chartPoly x = p := chartPoly_chart p hp
  have hUnit : scalarChartNorm x = 1 := by
    rw [scalarChartNorm, hx, ← polydiskNorm_eq_torusNorm, hnorm, ENNReal.toReal_one]
  have hLinear : linearChartNorm x = (polydiskNorm (homogeneousComponent 1 p)).toReal := by
    rw [linearChartNorm, scalarChartNorm, chartPoly_degreeMask_eq_homogeneousComponent, hx,
      polydiskNorm_eq_torusNorm]
  have h := hUnif x hUnit (by rwa [hLinear]) (by rwa [hLinear])
  rw [pinnedChartNorm, hx] at h
  rw [← ENNReal.ofReal_toReal (pinnedNorm_ne_top 2 p)]
  exact (ENNReal.ofReal_lt_ofReal_iff gamma_pos).mpr h

end Tridisk.ContactGeometry
