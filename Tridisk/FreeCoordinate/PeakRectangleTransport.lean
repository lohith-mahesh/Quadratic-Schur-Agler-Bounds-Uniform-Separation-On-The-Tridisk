import Tridisk.FreeCoordinate.CanonicalPeakGeometry
import Tridisk.FreeCoordinate.ChartSymmetry

/-! The tiny canonical enclosure transports to the four printed
rectangles by exact Cayley reflection and the two torus involutions. -/
namespace Tridisk.FreeCoordinate

open Complex Set
open scoped ComplexConjugate

private noncomputable def reflectPeak (t : ℝ) : ℝ := (1-t)/(1+t)

private theorem reflectPeak_involution {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    reflectPeak (reflectPeak t) = t := by
  have h₀ : 1+t ≠ 0 := ne_of_gt (by linarith only [ht.1])
  have h₁ : 1+reflectPeak t ≠ 0 :=
    ne_of_gt (by have hh := (reflect_mem t ht).1; change 0 ≤ reflectPeak t at hh; linarith)
  apply (div_eq_iff h₁).2
  unfold reflectPeak
  field_simp [h₀]
  ring

private theorem reflectPeak_distance {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |reflectPeak s-reflectPeak t| ≤ 2*|s-t| := by
  have h₀ : 0 < 1+s := by positivity
  have h₁ : 0 < 1+t := by positivity
  have he : reflectPeak s-reflectPeak t = -2*(s-t)/((1+s)*(1+t)) := by
    unfold reflectPeak
    field_simp [h₀.ne',h₁.ne']
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (mul_nonneg h₀.le h₁.le)]
  norm_num
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (by linarith only [hs]) (by linarith only [ht]))

private theorem chartOne_reflect_peak {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chart 1 (reflectPeak t) = conj (chart 2 t) := by
  have h := chart_conj_one (reflectPeak t) (reflect_mem t ht)
  change conj (chart 1 (reflectPeak t)) = -chart 0 (reflectPeak (reflectPeak t)) at h
  rw [reflectPeak_involution ht,← chart_two] at h
  simpa only [Complex.conj_conj] using congrArg (conj ·) h

private theorem chartThree_reflect_peak {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chart 3 (reflectPeak t) = conj (chart 0 t) := by
  have h := chart_conj_three (reflectPeak t) (reflect_mem t ht)
  change conj (chart 3 (reflectPeak t)) = chart 0 (reflectPeak (reflectPeak t)) at h
  rw [reflectPeak_involution ht] at h
  simpa only [Complex.conj_conj] using congrArg (conj ·) h

noncomputable def peakRectangleParameter (u : Fin 3 → ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  ![fun i => reflectPeak (u i), ![reflectPeak (u 1),reflectPeak (u 0),reflectPeak (u 2)],
    u, ![u 1,u 0,u 2]] k

def peakRectangleToContact : Fin 4 → Fin 4 := ![2,3,0,1]

theorem peakRectangleParameter_eval (u : Fin 3 → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (k : Fin 4) (i : Fin 3) :
    chart (peakRotation k i) (peakRectangleParameter u k i) =
      heightContact (fun j => chart (peakRotation 2 j) (u j)) (peakRectangleToContact k) i := by
  have hOne (i : Fin 3) := chartOne_reflect_peak (hu i)
  have hThree (i : Fin 3) := chartThree_reflect_peak (hu i)
  fin_cases k <;> fin_cases i
  · exact hOne 0
  · exact hOne 1
  · exact hThree 2
  · exact hOne 1
  · exact hOne 0
  · exact (hOne 2).trans (congrArg (conj ·) (chart_two (u 2)))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact chart_two (u 2)

theorem peakRectangleParameter_near (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i, peakRationalCenter i ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, |u i-peakRationalCenter i| < 1/(10^55 : ℝ))
    (k : Fin 4) (i : Fin 3) :
    |peakRectangleParameter u k i-peakRectangleParameter peakRationalCenter k i| ≤
      2/(10^55 : ℝ) := by
  have h_reflect j : |reflectPeak (u j)-reflectPeak (peakRationalCenter j)| ≤
      2/(10^55 : ℝ) :=
    (reflectPeak_distance (hu j).1 (hc j).1).trans
      (by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left (h j).le (by norm_num))
  have h_direct j : |u j-peakRationalCenter j| ≤ 2/(10^55 : ℝ) :=
    (h j).le.trans (by norm_num)
  fin_cases k <;> fin_cases i <;> first | exact h_reflect _ | exact h_direct _

theorem peakRectangleParameter_enclosed (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, |u i-peakRationalCenter i| < 1/(10^55 : ℝ))
    (k : Fin 4) (i : Fin 3) :
    (peakEndpoints k i).Encloses peakScale (peakRectangleParameter u k i) := by
  have hc (i : Fin 3) : peakRationalCenter i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> constructor <;> norm_num [peakRationalCenter]
  obtain ⟨hl,hh⟩ := abs_le.mp (peakRectangleParameter_near u hu hc h k i)
  have hc₀ : (peakLower k i : ℝ)/10000 + 2/(10^55 : ℝ) ≤
      peakRectangleParameter peakRationalCenter k i := by
    fin_cases k <;> fin_cases i <;>
      norm_num [peakLower,peakRectangleParameter,peakRationalCenter,reflectPeak]
  have hc₁ : peakRectangleParameter peakRationalCenter k i + 2/(10^55 : ℝ) ≤
      (peakUpper k i : ℝ)/10000 := by
    fin_cases k <;> fin_cases i <;>
      norm_num [peakUpper,peakRectangleParameter,peakRationalCenter,reflectPeak]
  apply (peakEndpoints_contains_iff k i _).2
  exact ⟨by linarith only [hl,hc₀],by linarith only [hh,hc₁]⟩

end Tridisk.FreeCoordinate
