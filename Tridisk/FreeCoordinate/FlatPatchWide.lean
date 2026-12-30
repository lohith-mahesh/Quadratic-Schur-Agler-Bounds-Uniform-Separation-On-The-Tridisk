import Tridisk.FreeCoordinate.FlatPatchCharts
import Tridisk.FreeCoordinate.ChartSymmetry

/-! In the common same-sign corner, subtracting the nonnegative null
shift preserves the larger coordinate box. -/

namespace Tridisk.FreeCoordinate

open Complex Certificates.BernsteinCube

def flatWideBox : RationalBox := ⟨fun _ => 0, fun _ => 2/25⟩

def flatCanonicalRetained (r s : Fin 4) : RationalBox :=
  if r=2 ∧ s=2 then flatWideBox else flatRetained r s 0

theorem flatContact_chart_bound_of_local (retained : RationalBox) (r s t : Fin 4)
    (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hlocal : retained.contains u →
      ‖pinnedValue flatIntegerCoefficients (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖ ≤
        (flatScaledValue : ℝ))
    (hext : OutsideWitness retained RationalBox.unit
      (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s t))) :
    ‖pinnedValue flatIntegerCoefficients (chart r (u 0)) (chart s (u 1)) (chart t (u 2))‖ ≤
      (flatScaledValue : ℝ) := by
  rcases hext u RationalBox.unit_ordered hu with hloc | hpos
  · exact hlocal (by simpa using hloc)
  · change 0 < value (coefficients (defect flatIntegerCoefficients flatScaledValue r s t))
      (u 0) (u 1) (u 2) at hpos
    rw [value_coefficients,powerValue_defect] at hpos
    have hp : 0 ≤ (1+(u 0)^2)^2*(1+(u 1)^2)^2*(1+(u 2)^2)^2 := by positivity
    have hd := pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by norm_num)) hp
    rw [← Complex.norm_mul_self_eq_normSq] at hd
    have hq : (0:ℝ) ≤ flatScaledValue := by norm_num [flatScaledValue]
    nlinarith only [hd,hq,norm_nonneg (pinnedValue flatIntegerCoefficients
      (chart r (u 0)) (chart s (u 1)) (chart t (u 2)))]

private theorem flatWide_scalar_bound (x y t : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) (2/25)) (hy : y ∈ Set.Icc (0:ℝ) (2/25))
    (ht : t ∈ Set.Icc (0:ℝ) (2/25)) :
    ‖flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t)‖ ≤
      978 + (flatParameter : ℝ) := by
  have h (u a : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (2/25)) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      |u-a*t| ≤ 2/25 := by
    rw [abs_le]
    have h₀ := mul_nonneg ha.1 ht.1
    have h₁ := mul_le_of_le_one_left ht.1 ha.2
    exact ⟨by linarith only [h₁,hu.1,ht.2], by linarith only [h₀,hu.2]⟩
  have ha (i : Fin 3) : (nullTransverse flatParameter i : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    have hr : ∀ i : Fin 3, 0 ≤ nullTransverse flatParameter i ∧
        nullTransverse flatParameter i ≤ 1 := by decide +kernel
    exact ⟨by exact_mod_cast (hr i).1, by exact_mod_cast (hr i).2⟩
  exact flatPatch_local_maximum_of_shift x y t
    (h x _ hx (ha 0)) (h y _ hy (ha 1)) (by rw [abs_of_nonneg ht.1]; exact ht.2)

theorem flatContact_wide_bound (u : Fin 3 → ℝ) (h : flatWideBox.contains u) :
    ‖pinnedValue flatIntegerCoefficients (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2))‖ ≤
      (flatScaledValue : ℝ) := by
  have hu (i : Fin 3) : u i ∈ Set.Icc (0:ℝ) (2/25) := by
    have hi := h i
    simpa [flatWideBox, Set.mem_Icc] using hi
  have hchart (t : ℝ) : chart 0 t = flatCayley t := by
    simp [chart,turn,GaussianInt.toComplex_def',flatCayley,flatUpper,flatLower,upper,lower]
  rw [chart_two,chart_two,hchart,hchart,hchart,flatPinned_eq_signed,norm_mul,Complex.norm_ofNat]
  have hscale : (flatScaledValue : ℝ) = 21972823 * (978+(flatParameter : ℝ)) := by
    norm_num [flatScaledValue,flatParameter]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left
    (flatWide_scalar_bound _ _ _ (hu 0) (hu 1) (hu 2)) (by norm_num)

end Tridisk.FreeCoordinate
