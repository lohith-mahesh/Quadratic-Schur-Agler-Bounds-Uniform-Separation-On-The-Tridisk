import Tridisk.FreeCoordinate.FourContactExteriorTransfer
import Tridisk.FreeCoordinate.FourContactBoxCenters
import Tridisk.FreeCoordinate.PeakAngularMatrix

/-! Pull each local problem back to B.1’s canonical box. The entire
reflected canonical box need not fit inside the other displayed boxes;
the symmetry is used on the base angular profile instead. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates Certificates.BernsteinCube
open scoped ComplexConjugate BigOperators

noncomputable def orbitAction (k : Fin 4) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p, ![p 1, p 0, -p 2], fun j => conj (p j), ![conj (p 1), conj (p 0), -conj (p 2)]] k

def orbitDirection (k : Fin 4) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v, ![v 1,v 0,v 2], fun j => -v j, ![-v 1,-v 0,-v 2]] k

theorem orbitDirection_involutive (k : Fin 4) (v : Fin 3 → ℝ) :
    orbitDirection k (orbitDirection k v) = v := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [orbitDirection]

theorem orbitDirection_sq_sum (k : Fin 4) (v : Fin 3 → ℝ) :
    (∑ j, (orbitDirection k v j)^2) = ∑ j, (v j)^2 := by
  fin_cases k <;> simp [orbitDirection, Fin.sum_univ_three] <;> ring

noncomputable def canonicalPoint (u : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun j => chart (peakRotation 2 j) (u j)

def CanonicalBox (u : Fin 3 → ℝ) : Prop := ∀ j, (peakEndpoints 2 j).Encloses peakScale (u j)

theorem canonicalBox_of_rectangle (u : Fin 3 → ℝ) (hu : (fourContactRectangle 2 2 0).contains u) :
    CanonicalBox u := by
  intro j
  rw [peakEndpoints_contains_iff]
  simpa [fourContactRectangle, rectangle, RationalBox.contains, peakLower, peakUpper] using hu j

theorem inCanonicalOrbitBox (p : Fin 3 → ℂ)
    (h : InBaseContactOrbit (p 0) (p 1) (p 2)) :
    ∃ k : Fin 4, ∃ u : Fin 3 → ℝ, CanonicalBox u ∧ p = orbitAction k (canonicalPoint u) := by
  obtain ⟨u, hr, h⟩ := h
  have hu := canonicalBox_of_rectangle u hr
  rcases h with he|he|he|he
  · refine ⟨0,u,hu,?_⟩
    funext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.1) he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) he
  · refine ⟨1,u,hu,?_⟩
    funext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.1) he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) he
  · refine ⟨2,u,hu,?_⟩
    funext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.1) he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) he
  · refine ⟨3,u,hu,?_⟩
    funext j
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.1) he
    · exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) he

noncomputable def reflectCoordinate (x : ℝ) : ℝ := (1 - x) / (1 + x)

def reverseRotation (r : Fin 4) : Fin 4 := ![3, 2, 1, 0] r

theorem chart_conj_reverse (r : Fin 4) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    conj (chart r u) = chart (reverseRotation r) (reflectCoordinate u) := by
  have hscale (k : Fin 4) (x : ℝ) : chart k x = (turn k : ℂ) * chart 0 x := by
    simp [chart, turn, GaussianInt.toComplex_def', mul_div_assoc]
  rw [hscale (reverseRotation r), reflectCoordinate, chart_reflect u hu]
  fin_cases r <;>
    simp [chart, reverseRotation, turn, upper, lower, GaussianInt.toComplex_def',
      mul_div_assoc, mul_assoc, sub_eq_add_neg, Complex.I_mul_I] <;>
    simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] <;> ring

noncomputable def canonicalCenter (s : Fin 4) : Fin 3 → ℝ :=
  let u := centerParameter s
  let r (j : Fin 3) := reflectCoordinate (u j)
  ![u, ![u 1,u 0,u 2], r, ![r 1,r 0,r 2]] s

theorem exact_centerParam_unit (s : Fin 4) (j : Fin 3) :
    centerParameter s j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases s <;> fin_cases j <;> norm_num [centerParameter, pointParameters, cayleyScale]

theorem canonicalCenter_mem (s : Fin 4) : CanonicalBox (canonicalCenter s) := by
  intro j
  rw [peakEndpoints_contains_iff]
  fin_cases s <;> fin_cases j
  · change (1353 : ℝ) / 10000 ≤ (135597783430451078818684668291736235058985369 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (135597783430451078818684668291736235058985369 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (1359 : ℝ) / 10000
    norm_num
  · change (237 : ℝ) / 10000 ≤ (23992810839587542260734402521375557699043156 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (23992810839587542260734402521375557699043156 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (243 : ℝ) / 10000
    norm_num
  · change (2542 : ℝ) / 10000 ≤ (254535199141093001306139464588894059714542195 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (254535199141093001306139464588894059714542195 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (2549 : ℝ) / 10000
    norm_num
  · change (1353 : ℝ) / 10000 ≤ (135597783430450766125807133195994249016008508 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (135597783430450766125807133195994249016008508 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (1359 : ℝ) / 10000
    norm_num
  · change (237 : ℝ) / 10000 ≤ (23992810839586961819855791605159221977096739 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (23992810839586961819855791605159221977096739 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (243 : ℝ) / 10000
    norm_num
  · change (2542 : ℝ) / 10000 ≤ (254535199141093868502883894248487757931114623 : ℝ) / 1000000000000000000000000000000000000000000000 ∧ (254535199141093868502883894248487757931114623 : ℝ) / 1000000000000000000000000000000000000000000000 ≤ (2549 : ℝ) / 10000
    norm_num
  · change (1353 : ℝ) / 10000 ≤ (1 - (761186952970562224849857454579863943845084549 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (761186952970562224849857454579863943845084549 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (761186952970562224849857454579863943845084549 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (761186952970562224849857454579863943845084549 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (1359 : ℝ) / 10000
    norm_num
  · change (237 : ℝ) / 10000 ≤ (1 - (953138712331554557009833692055928688886723608 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (953138712331554557009833692055928688886723608 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (953138712331554557009833692055928688886723608 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (953138712331554557009833692055928688886723608 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (243 : ℝ) / 10000
    norm_num
  · change (2542 : ℝ) / 10000 ≤ (1 - (594215930624570353265598294462483322162548456 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (594215930624570353265598294462483322162548456 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (594215930624570353265598294462483322162548456 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (594215930624570353265598294462483322162548456 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (2549 : ℝ) / 10000
    norm_num
  · change (1353 : ℝ) / 10000 ≤ (1 - (761186952970561739897681396233786573072942552 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (761186952970561739897681396233786573072942552 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (761186952970561739897681396233786573072942552 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (761186952970561739897681396233786573072942552 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (1359 : ℝ) / 10000
    norm_num
  · change (237 : ℝ) / 10000 ≤ (1 - (953138712331553449891172082314946755270735706 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (953138712331553449891172082314946755270735706 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (953138712331553449891172082314946755270735706 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (953138712331553449891172082314946755270735706 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (243 : ℝ) / 10000
    norm_num
  · change (2542 : ℝ) / 10000 ≤ (1 - (594215930624571455266455585708565173096041854 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (594215930624571455266455585708565173096041854 : ℝ) / 1000000000000000000000000000000000000000000000) ∧ (1 - (594215930624571455266455585708565173096041854 : ℝ) / 1000000000000000000000000000000000000000000000) / (1 + (594215930624571455266455585708565173096041854 : ℝ) / 1000000000000000000000000000000000000000000000) ≤ (2549 : ℝ) / 10000
    norm_num

theorem exact_center_orbit (s : Fin 4) :
    pointValue s = orbitAction s (canonicalPoint (canonicalCenter s)) := by
  funext j
  rw [pointValue_chart]
  fin_cases s
  · fin_cases j <;> rfl
  · fin_cases j
    · rfl
    · rfl
    · exact chart_two _
  · fin_cases j
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reverseRotation,
        pointRotation] using congrArg conj (chart_conj_reverse 1 _ (exact_centerParam_unit 2 0))
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reverseRotation,
        pointRotation] using congrArg conj (chart_conj_reverse 1 _ (exact_centerParam_unit 2 1))
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reverseRotation,
        pointRotation] using congrArg conj (chart_conj_reverse 3 _ (exact_centerParam_unit 2 2))
  · fin_cases j
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reverseRotation,
        pointRotation] using congrArg conj (chart_conj_reverse 1 _ (exact_centerParam_unit 3 0))
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reverseRotation,
        pointRotation] using congrArg conj (chart_conj_reverse 1 _ (exact_centerParam_unit 3 1))
    · simpa [orbitAction, canonicalPoint, canonicalCenter, peakRotation, reflectCoordinate,
        pointRotation] using congrArg conj (chart_conj_one _ (exact_centerParam_unit 3 2))

end Tridisk.FreeCoordinate.FourContact
