import Tridisk.FreeCoordinate.ChartDefect
import Tridisk.Certificates.IntervalBoxes

/-! Outward-enclosed complex values of the peak rectangles, with a common
integer scale. The chart identity is exact over the real field. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates
open scoped ComplexConjugate

def peakScale : ℤ := 10000000000
theorem peakScale_pos : 0 < peakScale := by decide

def realInterval (a b : ℤ) : ComplexInterval :=
  ⟨Interval.encloseRational peakScale a b, ⟨0, 0⟩⟩

theorem realInterval_sound (a b : ℤ) (hb : 0 < b) :
    (realInterval a b).Encloses peakScale (((a : ℝ) / b : ℝ) : ℂ) := by
  exact ⟨Interval.encloses_rational _ _ _ hb, by simp [realInterval, Interval.Encloses]⟩

def chartSquare (a : Interval) : Interval := Interval.sq peakScale a

def chartOne : Interval := ⟨peakScale, peakScale⟩

def chartReciprocal (a : Interval) : Interval :=
  Interval.recip peakScale (chartOne.add (chartSquare a))

def chartInterval (r : Fin 4) (a : Interval) : ComplexInterval :=
  let d := chartReciprocal a
  ⟨⟨peakScale * (turn r).re, peakScale * (turn r).re⟩,
    ⟨peakScale * (turn r).im, peakScale * (turn r).im⟩⟩ |> fun R =>
  ComplexInterval.mul peakScale R
    ⟨Interval.mul peakScale d (chartOne.sub (chartSquare a)),
      Interval.mul peakScale d (a.add a)⟩

theorem chart_cartesian (r : Fin 4) (t : ℝ) :
    chart r t = (turn r : ℂ) *
      ⟨(1 + t ^ 2)⁻¹ * (1 - t ^ 2), (1 + t ^ 2)⁻¹ * (t + t)⟩ := by
  rw [chart, div_eq_iff (lower_ne_zero _), mul_assoc]
  refine congrArg ((turn r : ℂ) * ·) ?_
  have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext <;>
    simp [upper, lower, Complex.mul_re, Complex.mul_im] <;>
    field_simp [h] <;> ring

theorem chartInterval_sound (r : Fin 4) {a : Interval} {t : ℝ}
    (ha : a.Encloses peakScale t) :
    (chartInterval r a).Encloses peakScale (chart r t) := by
  have h1 : chartOne.Encloses peakScale (1 : ℝ) := by simp [chartOne, Interval.Encloses]
  have hq := Interval.encloses_sq peakScale_pos ha
  have hd : 0 < (chartOne.add (chartSquare a)).lower := by
    unfold chartOne chartSquare Interval.add Interval.sq
    apply add_pos_of_pos_of_nonneg peakScale_pos
    apply Int.ediv_nonneg _ peakScale_pos.le
    split <;> positivity
  have hr := Interval.encloses_recip peakScale_pos hd (Interval.encloses_add h1 hq)
  rw [chart_cartesian]
  refine ComplexInterval.encloses_mul peakScale_pos ?_ ⟨
    Interval.encloses_mul peakScale_pos hr (Interval.encloses_sub h1 hq),
    Interval.encloses_mul peakScale_pos hr (Interval.encloses_add ha ha)⟩
  constructor
  · change (((peakScale * (turn r).re : ℤ) : ℝ) ≤ (peakScale : ℝ) * ((turn r : ℂ)).re) ∧
      ((peakScale : ℝ) * ((turn r : ℂ)).re ≤ ((peakScale * (turn r).re : ℤ) : ℝ))
    simp only [← GaussianInt.to_real_re, Int.cast_mul, le_refl, and_self]
  · change (((peakScale * (turn r).im : ℤ) : ℝ) ≤ (peakScale : ℝ) * ((turn r : ℂ)).im) ∧
      ((peakScale : ℝ) * ((turn r : ℂ)).im ≤ ((peakScale * (turn r).im : ℤ) : ℝ))
    simp only [← GaussianInt.to_real_im, Int.cast_mul, le_refl, and_self]

end Tridisk.FreeCoordinate

