import Tridisk.FreeCoordinate.PeakTinyEnclosure
import Tridisk.FreeCoordinate.HeightJacobianCertificate
import Tridisk.FreeCoordinate.ContactSymmetry

/-! The exact canonical maximum satisfies the hypotheses of the
angular stationarity enclosure. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates Set

@[simp] private theorem vectorThreeLast {A : Type*} (a b c : A) :
    (![a,b,c] : Fin 3 → A) 2 = c := rfl

theorem rationalPeakCenter_in_rectangle (i : Fin 3) :
    (peakEndpoints 2 i).Encloses peakScale (peakRationalCenter i) := by
  rw [peakEndpoints_contains_iff]
  have hlo (i : Fin 3) : peakLower 2 i = (![1353,237,2542] : Fin 3 → ℤ) i := rfl
  have hhi (i : Fin 3) : peakUpper 2 i = (![1359,243,2549] : Fin 3 → ℤ) i := rfl
  rw [hlo,hhi]
  fin_cases i <;> norm_num [peakRationalCenter]

theorem canonicalRectangle_subset_unit (i : Fin 3) {t : ℝ}
    (h : (peakEndpoints 2 i).Encloses peakScale t) : t ∈ Icc (-1 : ℝ) 1 := by
  have hh := (peakEndpoints_contains_iff 2 i t).1 h
  have hlo (i : Fin 3) : peakLower 2 i = (![1353,237,2542] : Fin 3 → ℤ) i := rfl
  have hhi (i : Fin 3) : peakUpper 2 i = (![1359,243,2549] : Fin 3 → ℤ) i := rfl
  rw [hlo,hhi] at hh
  fin_cases i <;> constructor <;> norm_num at hh ⊢ <;> linarith only [hh.1,hh.2]

theorem canonicalPeak_centerProfile_localMax (u : Fin 3 → ℝ)
    (hu : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) →
      Complex.normSq (peakDatumValue z) ≤
        Complex.normSq (peakDatumValue (fun i => chart (peakRotation 2 i) (u i)))) :
    IsLocalMax (centerProfile u) 1 := by
  let z := fun t : ℝ => fun i : Fin 3 =>
    peakCenterPoint i * exp ((centerDisplacement u i : ℂ)*I*(t : ℂ))
  have hz (t : ℝ) (i : Fin 3) : ‖z t i‖ = 1 := by
    simp [z,peakCenterPoint,norm_mul,chart_norm,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hProfile (t : ℝ) : centerProfile u t = Complex.normSq (peakDatumValue (z t)) := by
    unfold centerProfile peakDatumValue
    rw [angularCurve_agrees_with_rotated_polynomial]
  have hEnd (i : Fin 3) : z 1 i = chart (peakRotation 2 i) (u i) := by
    have h := chartAngularSegment_eval (peakRotation 2 i)
      (a := peakRationalCenter i) (b := u i) (t := 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    rw [show chartAngularSegment (peakRationalCenter i) (u i) 1 = u i by
      simp [chartAngularSegment,Real.tan_arctan]] at h
    exact h.symm
  exact Filter.Eventually.of_forall fun t => by
    rw [hProfile t,hProfile 1,show z 1 = _ from funext hEnd]
    exact hu (z t) (hz t)

theorem canonicalMaximum_tiny (u : Fin 3 → ℝ)
    (hbox : ∀ i, (peakEndpoints 2 i).Encloses peakScale (u i))
    (hmax : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) →
      Complex.normSq (peakDatumValue z) ≤
        Complex.normSq (peakDatumValue (fun i => chart (peakRotation 2 i) (u i)))) :
    ∀ i, |u i-peakRationalCenter i| < 1/(10^55 : ℝ) :=
  canonicalPeak_enclosed u rationalPeakCenter_in_rectangle hbox
    (fun i => canonicalRectangle_subset_unit i (rationalPeakCenter_in_rectangle i))
    (fun i => canonicalRectangle_subset_unit i (hbox i))
    (canonicalPeak_centerProfile_localMax u hmax)

end Tridisk.FreeCoordinate
