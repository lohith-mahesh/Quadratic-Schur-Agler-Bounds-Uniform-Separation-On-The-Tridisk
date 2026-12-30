import Tridisk.FreeCoordinate.JetMinorLocation
import Tridisk.FreeCoordinate.SchurIntervalMatrices

/-! Complex interval evaluation for the original parameter-22 contact jets. -/

namespace Tridisk.FreeCoordinate.SchurJetEnclosures

open Certificates
set_option maxRecDepth 5000
open scoped ComplexConjugate BigOperators
open Certificates.ContactMinor (evalPair)

abbrev S : ℤ := jetMinorScale

theorem scale_pos : 0 < S := by norm_num [jetMinorScale]

def scalarBox (a : Interval) : ComplexInterval := ⟨a, ⟨0,0⟩⟩

def rat (n d : ℤ) : ComplexInterval :=
  scalarBox (Interval.encloseRational S n d)

def imagBox : ComplexInterval := ⟨⟨0,0⟩,⟨S,S⟩⟩

def starBox (x : ComplexInterval) : ComplexInterval := ⟨x.re,x.im.neg⟩

def times (a b : ComplexInterval) : ComplexInterval := ComplexInterval.mul S a b

theorem scalarBox_sound {a : Interval} {x : ℝ} (h : a.Encloses S x) :
    (scalarBox a).Encloses S (x : ℂ) := by
  exact ⟨by simpa only [Complex.ofReal_re] using h,
    by simp [scalarBox, Interval.Encloses]⟩

theorem rat_sound (n d : ℤ) (hd : 0 < d) :
    (rat n d).Encloses S (((n : ℝ) / d : ℝ) : ℂ) :=
  scalarBox_sound (Interval.encloses_rational S n d hd)

theorem imagBox_sound : imagBox.Encloses S Complex.I := by
  simp [imagBox, ComplexInterval.Encloses, Interval.Encloses]

theorem starBox_sound {a : ComplexInterval} {x : ℂ} (h : a.Encloses S x) :
    (starBox a).Encloses S (conj x) :=
  ⟨by simpa only [Complex.conj_re] using h.1,
   by simpa only [Complex.conj_im] using Interval.encloses_neg h.2⟩

theorem times_sound {a b : ComplexInterval} {x y : ℂ}
    (ha : a.Encloses S x) (hb : b.Encloses S y) : (times a b).Encloses S (x*y) :=
  ComplexInterval.encloses_mul scale_pos ha hb

def total : (n : ℕ) → (Fin n → ComplexInterval) → ComplexInterval
  | 0, _ => ⟨⟨0,0⟩,⟨0,0⟩⟩
  | n+1, a => (a 0).add (total n (fun i => a i.succ))

theorem total_sound {n : ℕ} {a : Fin n → ComplexInterval} {x : Fin n → ℂ}
    (h : ∀ j, (a j).Encloses S (x j)) :
    (total n a).Encloses S (∑ j, x j) := by
  induction n with
  | zero => simp [total, ComplexInterval.Encloses, Interval.Encloses]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ComplexInterval.encloses_add (h 0) (ih (fun i => h i.succ))

/-- Direct Cayley coordinates, at the same dyadic scale as the eighteen-jet certificate. -/
def cayleyExpr (i : Fin 3) : IntervalExpr 3 × IntervalExpr 3 :=
  let u : IntervalExpr 3 := .coordinate i
  let q : IntervalExpr 3 := .sq u
  let h : IntervalExpr 3 := .recip (.add (.rational 1 1) q)
  let a : IntervalExpr 3 := .mul h (.add (.rational 1 1) (.neg q))
  let b : IntervalExpr 3 := .mul h (.add u u)
  if i = 2 then (a,b) else (.neg a,.neg b)

def entry (e : IntervalExpr 3) : Interval :=
  (e.enclosure S jetMinorParameterBox).getD ⟨0,0⟩

def baseBoxes (i : Fin 3) : ComplexInterval :=
  ⟨entry (cayleyExpr i).1,entry (cayleyExpr i).2⟩

noncomputable def canonicalPoint (t : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  chart (peakRotation 2 i) (t i)

theorem cayleyExpr_evaluates (t : Fin 3 → ℝ) (i : Fin 3) :
    evalPair t (cayleyExpr i) = canonicalPoint t i := by
  have he : peakRotation 2 i = if i = 2 then 0 else 2 := by fin_cases i <;> rfl
  rw [canonicalPoint,he,chart_cartesian]
  by_cases hi : i = 2 <;>
    apply Complex.ext <;>
    simp [cayleyExpr,hi,evalPair,IntervalExpr.eval,turn,GaussianInt.toComplex_def',
      Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

private theorem cayley_checks (i : Fin 3) :
    ((cayleyExpr i).1.enclosure S jetMinorParameterBox).isSome = true ∧
    ((cayleyExpr i).2.enclosure S jetMinorParameterBox).isSome = true := by
  fin_cases i <;> decide +kernel

theorem entry_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t)
    (e : IntervalExpr 3) (hsome : (e.enclosure S jetMinorParameterBox).isSome = true) :
    (entry e).Encloses S (e.eval t) := by
  unfold entry
  cases h : e.enclosure S jetMinorParameterBox with
  | none => simp [h] at hsome
  | some v => exact IntervalExpr.enclosure_sound e scale_pos ht h

theorem baseBoxes_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t)
    (i : Fin 3) : (baseBoxes i).Encloses S (canonicalPoint t i) := by
  rw [← cayleyExpr_evaluates]
  exact ⟨entry_sound ht _ (cayley_checks i).1,entry_sound ht _ (cayley_checks i).2⟩

def contactBoxes (x : Fin 3 → ComplexInterval) (k : Fin 4) : Fin 3 → ComplexInterval :=
  ![x, ![x 1,x 0,(x 2).neg], fun i => starBox (x i),
    ![starBox (x 1),starBox (x 0),starBox (x 2).neg]] k

theorem contactBoxes_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) (k : Fin 4) (i : Fin 3) :
    (contactBoxes a k i).Encloses S (heightContact x k i) := by
  fin_cases k
  · exact h i
  · fin_cases i
    · exact h 1
    · exact h 0
    · exact ComplexInterval.encloses_neg (h 2)
  · exact starBox_sound (h i)
  · fin_cases i
    · exact starBox_sound (h 1)
    · exact starBox_sound (h 0)
    · exact starBox_sound (ComplexInterval.encloses_neg (h 2))

def monomialBoxes (x : Fin 3 → ComplexInterval) (j : Fin 10) : ComplexInterval :=
  ![rat 1 1,x 0,x 1,x 2,times (x 0) (x 0),times (x 1) (x 1),times (x 2) (x 2),
    times (x 0) (x 1),times (x 0) (x 2),times (x 1) (x 2)] j

theorem monomialBoxes_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) (j : Fin 10) :
    (monomialBoxes a j).Encloses S (contactJetMonomial x j) := by
  have hone : (rat 1 1).Encloses S (1 : ℂ) := by
    simpa only [Int.cast_one,div_one,Complex.ofReal_one] using rat_sound 1 1 (by decide)
  fin_cases j
  · exact hone
  · exact h 0
  · exact h 1
  · exact h 2
  · simpa only [monomialBoxes,contactJetMonomial,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_two]
      using times_sound (h 0) (h 0)
  · simpa only [monomialBoxes,contactJetMonomial,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_two]
      using times_sound (h 1) (h 1)
  · simpa only [monomialBoxes,contactJetMonomial,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_two]
      using times_sound (h 2) (h 2)
  · exact times_sound (h 0) (h 1)
  · exact times_sound (h 0) (h 2)
  · exact times_sound (h 1) (h 2)

def coefficientNumerator : Fin 10 → ℤ := ![167,-407,-407,0,111,111,22,-225,180,-180]

def coefficientBoxes (j : Fin 10) : ComplexInterval := rat (coefficientNumerator j) 1000

noncomputable def coefficients (j : Fin 10) : ℂ :=
  ((((coefficientNumerator j : ℤ) : ℝ) / 1000 : ℝ) : ℂ)

theorem coefficientBoxes_sound (j : Fin 10) : (coefficientBoxes j).Encloses S (coefficients j) :=
  rat_sound _ _ (by decide)

noncomputable def value (c m : Fin 10 → ℂ) : ℂ := ∑ j, c j * m j

def valueBox (c m : Fin 10 → ComplexInterval) : ComplexInterval :=
  total 10 (fun j => times (c j) (m j))

theorem valueBox_sound {c m : Fin 10 → ComplexInterval} {u v : Fin 10 → ℂ}
    (hc : ∀ j, (c j).Encloses S (u j)) (hm : ∀ j, (m j).Encloses S (v j)) :
    (valueBox c m).Encloses S (value u v) :=
  total_sound (fun j => times_sound (hc j) (hm j))

theorem original_value (x : Fin 3 → ℂ) :
    value coefficients (contactJetMonomial x) = peakDatumValue x := by
  simp [value, coefficients, coefficientNumerator, contactJetMonomial, Fin.sum_univ_succ,
    peakDatumValue,manuscriptPinned_eval]
  ring

def angularWeight (j : Fin 10) (d : Fin 3) : ComplexInterval :=
  times imagBox (rat (contactJetDegree j d) 1)

theorem angularWeight_sound (j : Fin 10) (d : Fin 3) :
    (angularWeight j d).Encloses S (Complex.I * (contactJetDegree j d : ℂ)) := by
  apply times_sound imagBox_sound
  simpa using rat_sound (contactJetDegree j d) 1 (by decide)

def angularMonomialBox (m : Fin 10 → ComplexInterval) (d : Fin 3) (j : Fin 10) : ComplexInterval :=
  times (angularWeight j d) (m j)

noncomputable def angularMonomial (m : Fin 10 → ℂ) (d : Fin 3) (j : Fin 10) : ℂ :=
  (Complex.I * (contactJetDegree j d : ℂ)) * m j

theorem angularMonomialBox_sound {m : Fin 10 → ComplexInterval} {v : Fin 10 → ℂ}
    (h : ∀ j, (m j).Encloses S (v j)) (d : Fin 3) (j : Fin 10) :
    (angularMonomialBox m d j).Encloses S (angularMonomial v d j) :=
  times_sound (angularWeight_sound j d) (h j)

end Tridisk.FreeCoordinate.SchurJetEnclosures
