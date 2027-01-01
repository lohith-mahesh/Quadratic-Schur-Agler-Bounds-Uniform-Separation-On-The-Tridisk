import Tridisk.MixedDegree.PinnedSliceRadialPolynomial

/-! An executable degree-six Bernstein check for the radial cap. Each input
piece consists of rational endpoints and one rational interpolation node. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

abbrev RadialLine := Fin 7 → ℚ

private def powerShiftSix (p : RadialLine) (lo hi : ℚ) : RadialLine :=
  fun j => (hi-lo)^(j : ℕ) * ∑ k, p k * (Nat.choose k.val j.val : ℚ) * lo^(k.val-j.val)

private def powerToBernsteinSix (p : RadialLine) : RadialLine :=
  fun j => ∑ k, p k * (Nat.choose j.val k.val : ℚ) / (Nat.choose 6 k.val : ℚ)

private noncomputable def radialPowerValue (p : RadialLine) (x : ℝ) : ℝ :=
  ∑ i, (p i : ℝ)*x^(i : ℕ)

private noncomputable def radialBernsteinBasis (i : Fin 7) (x : ℝ) : ℝ :=
  (Nat.choose 6 i.val : ℝ) * x^i.val * (1-x)^(6-i.val)

private noncomputable def radialBernsteinValue (p : RadialLine) (x : ℝ) : ℝ :=
  ∑ i, (p i : ℝ) * radialBernsteinBasis i x

private theorem radialPowerValue_shift (p : RadialLine) (lo hi : ℚ) (x : ℝ) :
    radialPowerValue (powerShiftSix p lo hi) x =
      radialPowerValue p ((lo : ℝ)+((hi : ℝ)-(lo : ℝ))*x) := by
  simp [radialPowerValue,powerShiftSix,Fin.sum_univ_succ,Rat.cast_pow,Nat.choose]
  <;> push_cast
  <;> ring

private theorem radialBernsteinValue_power (p : RadialLine) (x : ℝ) :
    radialBernsteinValue (powerToBernsteinSix p) x = radialPowerValue p x := by
  simp [radialBernsteinValue,radialPowerValue,radialBernsteinBasis,powerToBernsteinSix,
    Fin.sum_univ_succ,Nat.choose]
  <;> push_cast
  <;> ring

/-- Power coefficients of the squared degree-six interpolation cap. -/
def pinnedSliceRadialCapCoefficients (a g β h : ℚ) : RadialLine :=
  let v := h^2/(1-h^2)
  let c0 := g+β
  let c1 := h*(g+β+2*a)
  let c2 := 1-β
  let c3 := h*(1-β-2*a)
  ![c0^2,2*c0*c1,c1^2+2*c0*c2-(1+v),2*c0*c3+2*c1*c2-2*h*(1+v),
    c2^2+2*c1*c3-h^2*(1+v)+v,2*c2*c3+2*h*v,c3^2+h^2*v]

private theorem pinnedSliceRadialCapCoefficients_eval (a g β h : ℚ) (x : ℝ) :
    radialPowerValue (pinnedSliceRadialCapCoefficients a g β h) x =
      pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) (h : ℝ) x := by
  simp only [radialPowerValue,pinnedSliceRadialCapCoefficients,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,
    pinnedSliceRadialCapPolynomial,pinnedSliceRadialCapL,Fin.val_succ,Fin.val_zero]
  <;> ring

/-- All exact Bernstein coefficients on one radius interval are nonnegative. -/
def pinnedSliceRadialCheck (a g β h lo hi : ℚ) : Bool :=
  let B := powerToBernsteinSix (powerShiftSix (pinnedSliceRadialCapCoefficients a g β h) lo hi)
  (List.finRange 7).all fun i => decide (0 ≤ B i)

/-- A checked rational piece proves the target polynomial inequality over
the whole real interval, not just at sampled radii. -/
theorem pinnedSliceRadialCheck_sound (a g β h lo hi : ℚ) (x : ℝ)
    (hcheck : pinnedSliceRadialCheck a g β h lo hi = true)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) (hlt : lo < hi) :
    0 ≤ pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) (h : ℝ) x := by
  have hp : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  have hδ : 0 < (hi : ℝ)-(lo : ℝ) := sub_pos.mpr hp
  let y := (x-(lo : ℝ))/((hi : ℝ)-(lo : ℝ))
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) hδ.le
  have hy' : y ≤ 1 := (div_le_one hδ).2 (sub_le_sub_right hhi _)
  have hre : (lo : ℝ)+((hi : ℝ)-(lo : ℝ))*y = x := by
    dsimp [y]
    field_simp [hδ.ne']
    <;> ring
  let B := powerToBernsteinSix (powerShiftSix (pinnedSliceRadialCapCoefficients a g β h) lo hi)
  change (List.finRange 7).all (fun i => decide (0 ≤ B i)) = true at hcheck
  have hB (i : Fin 7) : 0 ≤ (B i : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hcheck i (List.mem_finRange i))
  have hV : 0 ≤ radialBernsteinValue B y := by
    apply Finset.sum_nonneg
    intro i _
    have hB' := hB i
    unfold radialBernsteinBasis
    have hy'' : 0 ≤ 1-y := sub_nonneg.mpr hy'
    positivity
  dsimp only [B] at hV
  rwa [radialBernsteinValue_power,radialPowerValue_shift,hre,pinnedSliceRadialCapCoefficients_eval] at hV

end Tridisk.Certificates
