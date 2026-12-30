import Tridisk.FreeCoordinate.SchurVelocity
import Tridisk.FreeCoordinate.SchurVelocityTables

/-! Outward-rounded interval replay of the complementary Schur derivative
at the original stationary parameter-22 orbit. -/

namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open Certificates SchurJetEnclosures SchurVelocity
open SchurVelocityTables
set_option maxRecDepth 12000
open SchurIntervalMatrices (Encloses)
open scoped ComplexConjugate Matrix BigOperators

noncomputable def movingValue (x : Fin 3 → ℂ) (k : Fin 4) : ℂ :=
  let m := contactJetMonomial (heightContact x k)
  value (direction (heightSolution x)) m +
    ∑ i, first coefficients m i * (velocity x k i : ℂ)

def movingValueBox (k : Fin 4) : ComplexInterval :=
  let m := contactMonomials baseBoxes k
  (valueBox (directionBox heightBoxTable) m).add
    (total 3 (fun i => times (firstBox coefficientBoxes m i) (scalarBox (velocityBoxTable k i))))

theorem movingValueBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t) (k : Fin 4) :
    (movingValueBox k).Encloses S (movingValue (canonicalPoint t) k) := by
  have hm := contactMonomials_sound (baseBoxes_sound ht) k
  have hd := directionBox_sound (heightBoxTable_sound ht)
  exact ComplexInterval.encloses_add (valueBox_sound hd hm)
    (total_sound (fun i => times_sound (firstBox_sound coefficientBoxes_sound hm i)
      (scalarBox_sound (velocityBoxTable_sound ht k i))))

noncomputable def rowValue (r : Fin 5) (j : Fin 10) (c : ℂ) : ℂ :=
  ![c,-Complex.I*c,Complex.I*(contactJetDegree j 0 : ℂ)*c,
    Complex.I*(contactJetDegree j 1 : ℂ)*c,Complex.I*(contactJetDegree j 2 : ℂ)*c] r

def rowBox (r : Fin 5) (j : Fin 10) (c : ComplexInterval) : ComplexInterval :=
  ![c,times imagBox.neg c,times (angularWeight j 0) c,
    times (angularWeight j 1) c,times (angularWeight j 2) c] r

theorem rowBox_sound {a : ComplexInterval} {c : ℂ}
    (h : a.Encloses S c) (r : Fin 5) (j : Fin 10) : (rowBox r j a).Encloses S (rowValue r j c) := by
  fin_cases r
  · exact h
  · exact times_sound (ComplexInterval.encloses_neg imagBox_sound) h
  · exact times_sound (angularWeight_sound j 0) h
  · exact times_sound (angularWeight_sound j 1) h
  · exact times_sound (angularWeight_sound j 2) h

def degreeBox (j : Fin 10) (i : Fin 3) : Interval :=
  Interval.encloseRational S (contactJetDegree j i) 1

noncomputable def movingWeight (x : Fin 3 → ℂ) (k : Fin 4) (j : Fin 10) : ℝ :=
  ∑ i, (contactJetDegree j i : ℝ) * velocity x k i

def movingWeightBox (k : Fin 4) (j : Fin 10) : Interval :=
  SchurIntervalMatrices.dot S (degreeBox j) (velocityBoxTable k)

theorem movingWeightBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t)
    (k : Fin 4) (j : Fin 10) :
    (movingWeightBox k j).Encloses S (movingWeight (canonicalPoint t) k j) := by
  apply SchurIntervalMatrices.encloses_dot scale_pos _ (velocityBoxTable_sound ht k)
  intro i
  simpa [degreeBox] using Interval.encloses_rational S (contactJetDegree j i) 1 (by decide)

noncomputable def jetCore (x : Fin 3 → ℂ) (k : Fin 4) (j : Fin 10) : ℂ :=
  let z := heightContact x k
  conj (peakDatumValue z) * contactJetMonomial z j

def jetCoreBox (k : Fin 4) (j : Fin 10) : ComplexInterval :=
  let m := contactMonomials baseBoxes k
  times (starBox (valueBox coefficientBoxes m)) (m j)

theorem jetCoreBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t)
    (k : Fin 4) (j : Fin 10) : (jetCoreBox k j).Encloses S (jetCore (canonicalPoint t) k j) := by
  have hm := contactMonomials_sound (baseBoxes_sound ht) k
  have hp := valueBox_sound coefficientBoxes_sound hm
  rw [original_value] at hp
  exact times_sound (starBox_sound hp) (hm j)

noncomputable def movingJetCore (x : Fin 3 → ℂ) (k : Fin 4) (j : Fin 10) : ℂ :=
  conj (movingValue x k) * contactJetMonomial (heightContact x k) j +
    (Complex.I * (movingWeight x k j : ℂ)) * jetCore x k j

def movingJetCoreBox (k : Fin 4) (j : Fin 10) : ComplexInterval :=
  (times (starBox (movingValueBox k)) (contactMonomials baseBoxes k j)).add
    (times (times imagBox (scalarBox (movingWeightBox k j))) (jetCoreBox k j))

theorem movingJetCoreBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t)
    (k : Fin 4) (j : Fin 10) : (movingJetCoreBox k j).Encloses S (movingJetCore (canonicalPoint t) k j) :=
  ComplexInterval.encloses_add
    (times_sound (starBox_sound (movingValueBox_sound ht k)) (contactMonomials_sound (baseBoxes_sound ht) k j))
    (times_sound (times_sound imagBox_sound (scalarBox_sound (movingWeightBox_sound ht k j)))
      (jetCoreBox_sound ht k j))

def selectBox (b : Bool) (a : ComplexInterval) : Interval := if b then a.im.neg else a.re
noncomputable def selectPart (b : Bool) (a : ℂ) : ℝ := if b then -a.im else a.re

theorem selectBox_sound (b : Bool) {a : ComplexInterval} {z : ℂ} (h : a.Encloses S z) :
    (selectBox b a).Encloses S (selectPart b z) := by
  cases b
  · exact h.1
  · exact Interval.encloses_neg h.2

def remainingRow (i : Fin 2) : Fin 4 × Fin 5 := ![(1,4),(3,4)] i
def remainingColumn (j : Fin 2) : Bool × Fin 10 := ![(false,7),(true,7)] j

noncomputable def jetEntry (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5) (c : Bool × Fin 10) : ℝ :=
  selectPart c.1 (peakJetRow (heightContact x r.1) r.2 c.2)

def jetEntryBox (r : Fin 4 × Fin 5) (c : Bool × Fin 10) : Interval :=
  selectBox c.1 (rowBox r.2 c.2 (jetCoreBox r.1 c.2))

theorem jetEntryBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t) r c :
    (jetEntryBox r c).Encloses S (jetEntry (canonicalPoint t) r c) := by
  rw [jetEntry,peakJetRow_formula]
  exact selectBox_sound c.1 (rowBox_sound (jetCoreBox_sound ht r.1 c.2) r.2 c.2)

noncomputable def movingJetEntry (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5) (c : Bool × Fin 10) : ℝ :=
  selectPart c.1 (rowValue r.2 c.2 (movingJetCore x r.1 c.2))

def movingJetEntryBox (r : Fin 4 × Fin 5) (c : Bool × Fin 10) : Interval :=
  selectBox c.1 (rowBox r.2 c.2 (movingJetCoreBox r.1 c.2))

theorem movingJetEntryBox_sound {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t) r c :
    (movingJetEntryBox r c).Encloses S (movingJetEntry (canonicalPoint t) r c) :=
  selectBox_sound c.1 (rowBox_sound (movingJetCoreBox_sound ht r.1 c.2) r.2 c.2)

/-- The selected minor inverse, enclosed via the checked rational residual. -/
def inverseMinorBox (i j : Fin 18) : Interval :=
  ⟨(Interval.encloseRational S (jetMinorInverseInt i j) (10^35)).lower +
       (Interval.encloseRational S (-168) (10^30)).lower,
    (Interval.encloseRational S (jetMinorInverseInt i j) (10^35)).upper +
       (Interval.encloseRational S 168 (10^30)).upper⟩

noncomputable def B (x : Fin 3 → ℂ) : Matrix (Fin 18) (Fin 2) ℝ :=
  fun i j => jetEntry x (jetMinorRows i) (remainingColumn j)
noncomputable def C (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 18) ℝ :=
  fun i j => jetEntry x (remainingRow i) (jetMinorColumns j)
noncomputable def dA (x : Fin 3 → ℂ) : Matrix (Fin 18) (Fin 18) ℝ :=
  fun i j => movingJetEntry x (jetMinorRows i) (jetMinorColumns j)
noncomputable def dB (x : Fin 3 → ℂ) : Matrix (Fin 18) (Fin 2) ℝ :=
  fun i j => movingJetEntry x (jetMinorRows i) (remainingColumn j)
noncomputable def dC (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 18) ℝ :=
  fun i j => movingJetEntry x (remainingRow i) (jetMinorColumns j)
noncomputable def dD (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => movingJetEntry x (remainingRow i) (remainingColumn j)

noncomputable def originalSchurDerivative (t : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := canonicalPoint t
  let I := (selectedJetMinor t)⁻¹
  let L := C x * I
  let R := I * B x
  dD x - dC x * R + (L * dA x * R - L * dB x)

end Tridisk.FreeCoordinate.SchurDerivativeReplay
