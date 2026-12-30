import Tridisk.FreeCoordinate.CayleyAngularDistance

/-! The angular segment between two points in one closed Cayley box
stays in that same box. This allows a uniform Hessian bound to be used
along the segment, rather than only at its endpoints. -/

namespace Tridisk.FreeCoordinate

open Set

noncomputable def twoAngleDisplacement (a b : ℝ) : ℝ :=
  2*(Real.arctan b-Real.arctan a)

noncomputable def chartAngularSegment (a b t : ℝ) : ℝ :=
  Real.tan ((1-t)*Real.arctan a+t*Real.arctan b)

private theorem angularBlend_bounds {l u a b t : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t)*a+t*b ∈ Icc l u := by
  have h0 : 0 ≤ 1-t := sub_nonneg.2 ht.2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ha.1 h0,mul_le_mul_of_nonneg_left hb.1 ht.1]
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 h0,mul_le_mul_of_nonneg_left hb.2 ht.1]

theorem chartAngularSegment_mem {l u a b t : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (ht : t ∈ Icc (0 : ℝ) 1) :
    chartAngularSegment a b t ∈ Icc l u := by
  let f := Real.arctan
  let s := (1-t)*f a+t*f b
  have hB : s ∈ Icc (f l) (f u) := angularBlend_bounds
    ⟨Real.arctan_strictMono.monotone ha.1,Real.arctan_strictMono.monotone ha.2⟩
    ⟨Real.arctan_strictMono.monotone hb.1,Real.arctan_strictMono.monotone hb.2⟩ ht
  have hs : Real.arctan (Real.tan s) = s :=
    Real.arctan_tan ((Real.neg_pi_div_two_lt_arctan l).trans_le hB.1)
      (hB.2.trans_lt (Real.arctan_lt_pi_div_two u))
  have hl : f l ≤ Real.arctan (Real.tan s) := by rw [hs]; exact hB.1
  have hu' : Real.arctan (Real.tan s) ≤ f u := by rw [hs]; exact hB.2
  exact ⟨Real.arctan_strictMono.le_iff_le.mp hl,Real.arctan_strictMono.le_iff_le.mp hu'⟩

theorem chartAngularSegment_eval (r : Fin 4) {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chart r (chartAngularSegment a b t) =
      chart r a * Complex.exp (((twoAngleDisplacement a b : ℝ) : ℂ)*Complex.I*(t : ℂ)) := by
  let s := (1-t)*Real.arctan a+t*Real.arctan b
  have hm : s ∈ Icc (min (Real.arctan a) (Real.arctan b))
      (max (Real.arctan a) (Real.arctan b)) :=
    angularBlend_bounds ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ ht
  have hs : Real.arctan (Real.tan s) = s :=
    Real.arctan_tan
      ((lt_min (Real.neg_pi_div_two_lt_arctan a) (Real.neg_pi_div_two_lt_arctan b)).trans_le hm.1)
      (hm.2.trans_lt (max_lt (Real.arctan_lt_pi_div_two a) (Real.arctan_lt_pi_div_two b)))
  rw [chart_eq_angular,chart_eq_angular r a, mul_assoc, ← Complex.exp_add]
  congr 2
  change ((2*Real.arctan (Real.tan s) : ℝ) : ℂ)*Complex.I = _
  rw [hs]
  simp only [s,twoAngleDisplacement,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end Tridisk.FreeCoordinate
