import Tridisk.FreeCoordinate.FlatPatchMaximum
import Tridisk.FreeCoordinate.ContactSymmetry
import Tridisk.Certificates.ComposableBernstein

/-! Exact transport of the local flat-witness estimate to the retained
quarter-circle chart boxes. The exterior certificate is a separate input. -/

namespace Tridisk.FreeCoordinate

open Complex
open Certificates.BernsteinCube

def flatIntegerCoefficients (m : Fin 9) : ℤ :=
  if m = 5 then 532542600 else 21972823 * manuscriptCoefficients 0 m

def flatScaledValue : ℤ := 978 * 21972823 + 532542600

def flatRetained (r s t : Fin 4) : RationalBox :=
  if (r = 1 ∨ r = 2) ∧ (s = 1 ∨ s = 2) then
    let rotations : Fin 3 → Fin 4 := ![r, s, t]
    ⟨fun i => if (rotations i).val % 2 = 1 then (92 : ℚ) / 100 else 0,
      fun i => if (rotations i).val % 2 = 1 then 1 else (45 : ℚ) / 1000⟩
  else ⟨fun _ => 2, fun _ => 3⟩

noncomputable def flatChartShift (r : Fin 4) (u : ℝ) : ℝ :=
  if r.val % 2 = 1 then (u-1)/(u+1) else u

noncomputable def flatChartCenter (r : Fin 4) : ℂ :=
  if r=1 ∨ r=2 then -1 else 1

private theorem flatCayley_rotate (u : ℝ) (hu : 0 ≤ u) :
    I * flatCayley u = -flatCayley ((u-1)/(u+1)) := by
  have hd : (u : ℂ)+1 ≠ 0 := by
    have hr : u+1 ≠ 0 := by linarith
    exact_mod_cast hr
  unfold flatCayley
  rw [← neg_div, ← mul_div_assoc, div_eq_div_iff (flatLower_ne_zero _) (flatLower_ne_zero _)]
  unfold flatUpper flatLower
  push_cast
  field_simp [hd]
  linear_combination (-I*(u : ℂ)^2+I*(u : ℂ)+(u : ℂ)+1) * Complex.I_sq

private theorem flatChart_eq (r : Fin 4) (u : ℝ) (hu : 0 ≤ u) :
    chart r u = flatChartCenter r * flatCayley (flatChartShift r u) := by
  rw [chart, mul_div_assoc]
  change (turn r : ℂ) * flatCayley u = _
  have h := flatCayley_rotate u hu
  fin_cases r <;> norm_num [turn,GaussianInt.toComplex_def',flatChartShift,flatChartCenter,Fin.ext_iff,neg_mul,h]

private theorem flatChartShift_small (r : Fin 4) (u : ℝ)
    (hlo : (if r.val % 2 = 1 then (92 : ℝ)/100 else 0) ≤ u)
    (hhi : u ≤ (if r.val % 2 = 1 then 1 else (45 : ℝ)/1000)) :
    |flatChartShift r u| ≤ 45/1000 := by
  by_cases hr : r.val % 2 = 1
  · simp only [hr,if_true] at hlo hhi
    simp only [flatChartShift,hr,if_true,abs_div]
    rw [abs_of_nonpos (sub_nonpos.mpr hhi), abs_of_nonneg (by linarith : 0 ≤ u+1)]
    have hpos : 0 < u+1 := by linarith
    apply (div_le_iff₀ hpos).2
    linarith
  · simp only [hr,if_false] at hlo hhi
    simpa [flatChartShift,hr,abs_of_nonneg hlo] using hhi

private theorem flatSignedValue_swap (x y z : ℂ) :
    flatSignedValue y x (-z) = flatSignedValue x y z := by
  unfold flatSignedValue
  ring

theorem flatPinned_eq_signed (x y z : ℂ) :
    pinnedValue flatIntegerCoefficients (-x) (-y) z =
      (21972823 : ℂ) * flatSignedValue x y z := by
  unfold flatIntegerCoefficients
  rw [pinned_flat_sample]
  unfold flatSignedValue flatParameter
  push_cast
  ring

theorem flatInteger_contact_value :
    pinnedValue flatIntegerCoefficients (-1) (-1) 1 = (flatScaledValue : ℂ) := by
  unfold flatIntegerCoefficients
  rw [pinned_flat_sample]
  norm_num [flatScaledValue]

theorem flatContact_retained_bound (r s t : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (h : (flatRetained r s t).contains u) :
    ‖pinnedValue flatIntegerCoefficients (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖ ≤
      (flatScaledValue : ℝ) := by
  classical
  by_cases hft : (r=1 ∨ r=2) ∧ (s=1 ∨ s=2)
  · have hr : flatChartCenter r = -1 := if_pos hft.1
    have hs : flatChartCenter s = -1 := if_pos hft.2
    let rotations : Fin 3 → Fin 4 := ![r,s,t]
    have hsmall (i : Fin 3) : |flatChartShift (rotations i) (u i)| ≤ 45/1000 := by
      have hh := h i
      simp only [flatRetained,hft,if_true] at hh
      apply flatChartShift_small
      · by_cases hi : (rotations i).val % 2 = 1
        · simpa [rotations,hi] using hh.1
        · simpa [rotations,hi] using hh.1
      · by_cases hi : (rotations i).val % 2 = 1
        · simpa [rotations,hi] using hh.2
        · simpa [rotations,hi] using hh.2
    rw [flatChart_eq r _ (hu 0).1, flatChart_eq s _ (hu 1).1, flatChart_eq t _ (hu 2).1,
      hr,hs,neg_one_mul,neg_one_mul,flatPinned_eq_signed]
    let x := flatChartShift r (u 0)
    let y := flatChartShift s (u 1)
    let z := flatChartShift t (u 2)
    change ‖(21972823 : ℂ) * flatSignedValue (flatCayley x) (flatCayley y)
      (flatChartCenter t * flatCayley z)‖ ≤ _
    rw [norm_mul, Complex.norm_ofNat]
    have hscale : (flatScaledValue : ℝ) = 21972823 * (978+(flatParameter : ℝ)) := by
      norm_num [flatScaledValue,flatParameter]
    rw [hscale]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hx : |x| ≤ 45/1000 := hsmall 0
    have hy : |y| ≤ 45/1000 := hsmall 1
    have hz : |z| ≤ 45/1000 := hsmall 2
    by_cases hzsign : t=1 ∨ t=2
    · rw [flatChartCenter,if_pos hzsign,neg_one_mul, ← flatSignedValue_swap (flatCayley x) (flatCayley y) (-flatCayley z)]
      simp only [neg_neg]
      exact flatPatch_local_maximum y x z hy hx hz
    · rw [flatChartCenter,if_neg hzsign,one_mul]
      exact flatPatch_local_maximum x y z hx hy hz
  · have hh := h (0 : Fin 3)
    simp only [flatRetained,hft,if_false,Rat.cast_ofNat] at hh
    linarith only [hh.1,(hu 0).2]

theorem flatContact_chart_bound (r s t : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hext : OutsideWitness (flatRetained r s t) RationalBox.unit
      (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s t))) :
    ‖pinnedValue flatIntegerCoefficients (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖ ≤
      (flatScaledValue : ℝ) := by
  rcases hext u RationalBox.unit_ordered hu with hloc | hpos
  · exact flatContact_retained_bound r s t u hu (by simpa using hloc)
  · change 0 < value (coefficients (defect flatIntegerCoefficients flatScaledValue r s t))
      (u 0) (u 1) (u 2) at hpos
    rw [value_coefficients,powerValue_defect] at hpos
    have hp : 0 ≤ (1+(u 0)^2)^2*(1+(u 1)^2)^2*(1+(u 2)^2)^2 := by positivity
    have hd := pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by norm_num)) hp
    rw [← Complex.norm_mul_self_eq_normSq] at hd
    have hq : (0:ℝ) ≤ flatScaledValue := by norm_num [flatScaledValue]
    nlinarith only [hd,hq,norm_nonneg (pinnedValue flatIntegerCoefficients
      (chart r (u 0)) (chart s (u 1)) (chart t (u 2)))]

/-- Transfer any checked exterior certificate to a full scalar torus bound. -/
theorem flatPoint_bound_of_outside
    (hext : ∀ r s t : Fin 4, OutsideWitness (flatRetained r s t) RationalBox.unit
      (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s t)))
    (x y z : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ) := by
  obtain ⟨r, a, ha, rfl⟩ := exists_chart x hx
  obtain ⟨s, b, hb, rfl⟩ := exists_chart y hy
  obtain ⟨t, c, hc, rfl⟩ := exists_chart z hz
  let u : Fin 3 → ℝ := ![a,b,c]
  have hu (i : Fin 3) : u i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> assumption
  exact flatContact_chart_bound r s t u hu (hext r s t)

end Tridisk.FreeCoordinate
