import Tridisk.ContactGeometry.LocalDataDistance
import Tridisk.ContactGeometry.GaugeNorms
import Tridisk.ContactGeometry.LocalRigidityCoordinates

/-! The explicit chart comparison yields an open neighborhood of the
equilateral witness before imposing any gauge on its coefficients. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal Topology

private theorem eventually_pinned_strict_of_adjusted_near :
    ∀ᶠ p in 𝓝 equilateralData, p.2.2.IsSymm → 0 < dataDistance (adjustedData p) →
      pinnedNorm 2 (polynomialOfData p.1 p.2.1 p.2.2) <
        ENNReal.ofReal gamma * polydiskNorm (polynomialOfData p.1 p.2.1 p.2.2) := by
  have hD := continuous_dataDistance.continuousAt.comp continuousAt_adjustedData
  have hDsmall := hD.eventually_mem (s := Set.Iio (1/10^15))
    (Iio_mem_nhds (show dataDistance (adjustedData equilateralData) < 1/10^15 by
      rw [adjustedData_equilateral,dataDistance_equilateral]
      positivity))
  filter_upwards [data_normalization_near,hDsmall] with p hp hsmall hSymm hpos
  obtain ⟨hu,ht,hR,hGauge⟩ := hp
  let t : ℂ := dataScale p
  let u := dataPhase p
  let q := adjustedData p
  have ht' : t ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsymQ : q.2.2.IsSymm := by
    have hm := phaseMatrix_symm u hSymm
    funext i j
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hm
    exact congrArg (t * ·) he
  have hlt := pinned_local_rigidity_real_square q.1 q.2.1 q.2.2 hsymQ hR hGauge hpos (show dataDistance q < 1/10^15 from hsmall).le
  let P := polynomialOfData q.1 q.2.1 q.2.2
  change (pinnedNorm 2 P).toReal < gamma*(polydiskNorm P).toReal at hlt
  have hPtop : polydiskNorm P ≠ ⊤ := by rw [polydiskNorm_eq_torusNorm]; exact (torusNorm_lt_top P).ne
  have hz : (ENNReal.ofReal gamma * polydiskNorm P).toReal = gamma*(polydiskNorm P).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal gamma_pos.le]
  have hlt' : pinnedNorm 2 P < ENNReal.ofReal gamma * polydiskNorm P := by
    rw [← hz] at hlt
    exact (ENNReal.toReal_lt_toReal (pinnedNorm_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPtop)).mp hlt
  have he : P = t • coordinateScale u (polynomialOfData p.1 p.2.1 p.2.2) :=
    (scale_polynomialOfData t p.1 p.2.1 u p.2.2).symm
  rw [he] at hlt'
  exact (pinned_gauge_equivalence 2 _ u hu t ht').mp hlt'

/-- Strict local comparison modulo scalar multiplication and independent
coordinate phases. Every point in the fixed open coefficient neighborhood
is either equivalent to the equilateral witness or has strictly smaller
pinned ratio. -/
theorem eventually_equilateral_or_pinned_strict :
    ∀ᶠ p in 𝓝 equilateralData, p.2.2.IsSymm →
      (∃ (t : ℂ) (u : Fin 3 → ℂ), t ≠ 0 ∧ (∀ i, ‖u i‖ = 1) ∧
        t • coordinateScale u (polynomialOfData p.1 p.2.1 p.2.2) = equilateralPolynomial) ∨
      pinnedNorm 2 (polynomialOfData p.1 p.2.1 p.2.2) <
        ENNReal.ofReal gamma * polydiskNorm (polynomialOfData p.1 p.2.1 p.2.2) := by
  filter_upwards [eventually_pinned_strict_of_adjusted_near,data_normalization_near] with p hloc hdata hs
  let q := adjustedData p
  by_cases hq : 0 < dataDistance q
  · exact Or.inr (hloc hs hq)
  · obtain ⟨hu,ht,hReal,_⟩ := hdata
    let t : ℂ := dataScale p
    let u := dataPhase p
    apply Or.inl
    refine ⟨t,u,Complex.ofReal_ne_zero.mpr ht.ne',hu,?_⟩
    rw [scale_polynomialOfData]
    change polynomialOfData q.1 q.2.1 q.2.2 = _
    have hSymm : q.2.2.IsSymm := Matrix.IsSymm.ext fun i j =>
      congrArg (t * ·) ((phaseMatrix_symm u hs).apply i j)
    have hz := equilateralDifference_zero_of_dataDistance_zero (p := q)
      (le_antisymm (le_of_not_gt hq) (chartDistance_nonneg _))
    have he := equilateralDifference_polynomial q.1 q.2.1 q.2.2 hSymm hReal
    have hzero : contactPolynomial 0 = 0 := by simp [contactPolynomial]
    rw [hz,hzero,add_zero] at he
    exact he.symm

/-- The local comparison is strict whenever the linear part is nonzero. -/
theorem eventually_pinned_strict_near_equilateral :
    ∀ᶠ p in 𝓝 equilateralData, p.2.2.IsSymm → p.2.1 ≠ 0 →
      pinnedNorm 2 (polynomialOfData p.1 p.2.1 p.2.2) <
        ENNReal.ofReal gamma * polydiskNorm (polynomialOfData p.1 p.2.1 p.2.2) := by
  filter_upwards [eventually_pinned_strict_of_adjusted_near,data_normalization_near] with p hloc hdata hs hL
  obtain ⟨hu,ht,hR,_⟩ := hdata
  have hLinear : (adjustedData p).2.1 ≠ 0 := by
    intro h
    apply hL
    funext i
    have hi := congrFun h i
    change (dataScale p : ℂ)*dataPhase p i*p.2.1 i = 0 at hi
    have hti : (dataScale p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hui : dataPhase p i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero)
    exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero hti hui)
  exact hloc hs (dataDistance_pos_of_linear hR hLinear)

end Tridisk.ContactGeometry
