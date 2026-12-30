import Tridisk.FreeCoordinate.SchurJetEnclosures

/-! The two exact linear solves in the original Appendix B.2 replay:
the selected height coordinates and each stationary angular velocity. -/

namespace Tridisk.FreeCoordinate.SchurVelocity

open Certificates SchurJetEnclosures
open scoped ComplexConjugate BigOperators Matrix


def mvBox {n m : ℕ} (A : Fin n → Fin m → Interval) (b : Fin m → Interval) (i : Fin n) : Interval :=
  SchurIntervalMatrices.dot S (A i) b

theorem mvBox_sound {n m : ℕ} {A : Fin n → Fin m → Interval} {b : Fin m → Interval}
    {X : Matrix (Fin n) (Fin m) ℝ} {v : Fin m → ℝ}
    (hA : SchurIntervalMatrices.Encloses S A X) (hb : ∀ j, (b j).Encloses S (v j)) (i : Fin n) :
    (mvBox A b i).Encloses S ((X *ᵥ v) i) :=
  SchurIntervalMatrices.encloses_dot scale_pos (hA i) hb

def twiceReBox (a : ComplexInterval) : Interval := (times (rat 2 1) a).re

theorem twiceReBox_sound {a : ComplexInterval} {x : ℂ} (h : a.Encloses S x) :
    (twiceReBox a).Encloses S (2*x.re) := by
  simpa [twiceReBox,Complex.mul_re] using
    (times_sound (rat_sound 2 1 (by decide)) h).1

def heightDirectionBox (m : Fin 10 → ComplexInterval) (j : Fin 3) : ComplexInterval :=
  ![m 3,times imagBox (m 8),times imagBox (m 6)] j

theorem heightDirectionBox_sound {x : Fin 3 → ℂ} {m : Fin 10 → ComplexInterval}
    (h : ∀ j, (m j).Encloses S (contactJetMonomial x j)) (j : Fin 3) :
    (heightDirectionBox m j).Encloses S (heightVariation x j) := by
  fin_cases j
  · exact h 3
  · simpa [heightDirectionBox,heightVariation,contactJetMonomial,mul_assoc] using
      times_sound imagBox_sound (h 8)
  · simpa [heightDirectionBox,heightVariation,contactJetMonomial,pow_two,mul_assoc] using
      times_sound imagBox_sound (h 6)

noncomputable def sourceHeight (x : Fin 3 → ℂ) (k : Fin 4) : ℝ :=
  let y := heightContact x k
  (2*conj (peakDatumValue y)*(Complex.I*y 2)).re

noncomputable def heightSource (x : Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  sourceHeight x i.castSucc - sourceHeight x i.succ

def contactMonomials (x : Fin 3 → ComplexInterval) (k : Fin 4) : Fin 10 → ComplexInterval :=
  monomialBoxes (contactBoxes x k)

theorem contactMonomials_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) (k : Fin 4) (j : Fin 10) :
    (contactMonomials a k j).Encloses S (contactJetMonomial (heightContact x k) j) :=
  monomialBoxes_sound (contactBoxes_sound h k) j

def sourceHeightBox (a : Fin 3 → ComplexInterval) (k : Fin 4) : Interval :=
  let m := contactMonomials a k
  twiceReBox (times (starBox (valueBox coefficientBoxes m)) (times imagBox (m 3)))

def heightSourceBox (a : Fin 3 → ComplexInterval) (i : Fin 3) : Interval :=
  (sourceHeightBox a i.castSucc).sub (sourceHeightBox a i.succ)

theorem sourceHeightBox_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) (k : Fin 4) :
    (sourceHeightBox a k).Encloses S (sourceHeight x k) := by
  have hM := contactMonomials_sound h k
  have hV := valueBox_sound coefficientBoxes_sound hM
  rw [original_value] at hV
  simpa [sourceHeightBox,sourceHeight,contactJetMonomial,Complex.mul_re,mul_assoc] using
    twiceReBox_sound (times_sound (starBox_sound hV) (times_sound imagBox_sound (hM 3)))

theorem heightSourceBox_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) (j : Fin 3) :
    (heightSourceBox a j).Encloses S (heightSource x j) :=
  Interval.encloses_sub (sourceHeightBox_sound h j.castSucc) (sourceHeightBox_sound h j.succ)

def heightEntryBox (a : Fin 3 → ComplexInterval) (k : Fin 4) (j : Fin 3) : Interval :=
  let m := contactMonomials a k
  twiceReBox (times (starBox (valueBox coefficientBoxes m)) (heightDirectionBox m j))

def heightMatrixBox (a : Fin 3 → ComplexInterval) (i j : Fin 3) : Interval :=
  (heightEntryBox a i.succ j).sub (heightEntryBox a i.castSucc j)

theorem heightMatrixBox_sound {a : Fin 3 → ComplexInterval} {x : Fin 3 → ℂ}
    (h : ∀ i, (a i).Encloses S (x i)) :
    SchurIntervalMatrices.Encloses S (heightMatrixBox a) (selectedHeightJacobian x) := by
  intro i j
  have he (k : Fin 4) :
      (heightEntryBox a k j).Encloses S
        (2*conj (peakDatumValue (heightContact x k))*heightVariation (heightContact x k) j).re := by
    have hm := contactMonomials_sound h k
    have hp := valueBox_sound coefficientBoxes_sound hm
    rw [original_value] at hp
    simpa [heightEntryBox,Complex.mul_re,mul_assoc] using
      twiceReBox_sound (times_sound (starBox_sound hp) (heightDirectionBox_sound hm j))
  rw [selectedHeightJacobian_apply]
  exact Interval.encloses_sub (he i.succ) (he i.castSucc)

noncomputable def heightSolution (x : Fin 3 → ℂ) : Fin 3 → ℝ :=
  (selectedHeightJacobian x)⁻¹ *ᵥ heightSource x

def heightSolutionBox (a : Fin 3 → ComplexInterval) : Fin 3 → Interval :=
  mvBox (SchurIntervalMatrices.inverseBox3 S (heightMatrixBox a)) (heightSourceBox a)

theorem heightPivot :
    0 < (SchurIntervalMatrices.determinantBox3 S (heightMatrixBox baseBoxes)).lower ∨
      (SchurIntervalMatrices.determinantBox3 S (heightMatrixBox baseBoxes)).upper < 0 := by
  decide +kernel

theorem heightSolutionBox_sound {t : Fin 3 → ℝ} (h : jetMinorParameterBox.Encloses S t) (i : Fin 3) :
    (heightSolutionBox baseBoxes i).Encloses S (heightSolution (canonicalPoint t) i) :=
  mvBox_sound (SchurIntervalMatrices.encloses_nonsingInv3 scale_pos (heightMatrixBox_sound (baseBoxes_sound h)) heightPivot)
    (heightSourceBox_sound (baseBoxes_sound h)) i

noncomputable def direction (v : Fin 3 → ℝ) (j : Fin 10) : ℂ :=
  if j = 3 then ⟨v 0,1⟩ else if j = 6 then ⟨0,v 2⟩ else if j = 8 then ⟨0,v 1⟩ else 0

def directionBox (v : Fin 3 → Interval) (j : Fin 10) : ComplexInterval :=
  if j = 3 then ⟨v 0,⟨S,S⟩⟩ else if j = 6 then ⟨⟨0,0⟩,v 2⟩ else
    if j = 8 then ⟨⟨0,0⟩,v 1⟩ else ⟨⟨0,0⟩,⟨0,0⟩⟩

theorem directionBox_sound {u : Fin 3 → Interval} {v : Fin 3 → ℝ}
    (h : ∀ i, (u i).Encloses S (v i)) (j : Fin 10) :
    (directionBox u j).Encloses S (direction v j) := by
  by_cases h3 : j = 3
  · exact ⟨by simpa [directionBox,direction,h3] using h 0,
      by simp [directionBox,direction,h3,Interval.Encloses]⟩
  by_cases h6 : j = 6
  · exact ⟨by simp [directionBox,direction,h3,h6,Interval.Encloses],
      by simpa [directionBox,direction,h3,h6] using h 2⟩
  by_cases h8 : j = 8
  · exact ⟨by simp [directionBox,direction,h3,h6,h8,Interval.Encloses],
      by simpa [directionBox,direction,h3,h6,h8] using h 1⟩
  · simp [directionBox,direction,h3,h6,h8,ComplexInterval.Encloses,Interval.Encloses]

noncomputable def first (c m : Fin 10 → ℂ) (d : Fin 3) : ℂ := value c (angularMonomial m d)
noncomputable def second (c m : Fin 10 → ℂ) (i j : Fin 3) : ℂ :=
  value c (angularMonomial (angularMonomial m j) i)

def firstBox (c m : Fin 10 → ComplexInterval) (d : Fin 3) : ComplexInterval :=
  valueBox c (angularMonomialBox m d)
def secondBox (c m : Fin 10 → ComplexInterval) (i j : Fin 3) : ComplexInterval :=
  valueBox c (angularMonomialBox (angularMonomialBox m j) i)

theorem firstBox_sound {c m : Fin 10 → ComplexInterval} {u v : Fin 10 → ℂ}
    (hc : ∀ j, (c j).Encloses S (u j)) (hm : ∀ j, (m j).Encloses S (v j)) (d : Fin 3) :
    (firstBox c m d).Encloses S (first u v d) := valueBox_sound hc (angularMonomialBox_sound hm d)

theorem secondBox_sound {c m : Fin 10 → ComplexInterval} {u v : Fin 10 → ℂ}
    (hc : ∀ j, (c j).Encloses S (u j)) (hm : ∀ j, (m j).Encloses S (v j)) (i j : Fin 3) :
    (secondBox c m i j).Encloses S (second u v i j) :=
  valueBox_sound hc (angularMonomialBox_sound (angularMonomialBox_sound hm j) i)

noncomputable def angularHessian (m : Fin 10 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    2*(conj (value coefficients m)*second coefficients m i j +
      conj (first coefficients m i)*first coefficients m j).re

def angularHessianBox (m : Fin 10 → ComplexInterval) (i j : Fin 3) : Interval :=
  twiceReBox ((times (starBox (valueBox coefficientBoxes m)) (secondBox coefficientBoxes m i j)).add
     (times (starBox (firstBox coefficientBoxes m i)) (firstBox coefficientBoxes m j)))

theorem angularHessianBox_sound {a : Fin 10 → ComplexInterval} {m : Fin 10 → ℂ}
    (h : ∀ j, (a j).Encloses S (m j)) : SchurIntervalMatrices.Encloses S (angularHessianBox a) (angularHessian m) :=
  fun i j => twiceReBox_sound (ComplexInterval.encloses_add
    (times_sound (starBox_sound (valueBox_sound coefficientBoxes_sound h))
      (secondBox_sound coefficientBoxes_sound h i j))
    (times_sound (starBox_sound (firstBox_sound coefficientBoxes_sound h i))
      (firstBox_sound coefficientBoxes_sound h j)))

noncomputable def angularSource (h m : Fin 10 → ℂ) (j : Fin 3) : ℝ :=
  -(2*(conj (value coefficients m)*first h m j +
    conj (value h m)*first coefficients m j).re)

def angularSourceBox (h m : Fin 10 → ComplexInterval) (j : Fin 3) : Interval :=
  (twiceReBox ((times (starBox (valueBox coefficientBoxes m)) (firstBox h m j)).add
    (times (starBox (valueBox h m)) (firstBox coefficientBoxes m j)))).neg

theorem angularSourceBox_sound {c a : Fin 10 → ComplexInterval} {u m : Fin 10 → ℂ}
    (hc : ∀ j, (c j).Encloses S (u j)) (hm : ∀ j, (a j).Encloses S (m j)) (j : Fin 3) :
    (angularSourceBox c a j).Encloses S (angularSource u m j) :=
  Interval.encloses_neg (twiceReBox_sound (ComplexInterval.encloses_add
    (times_sound (starBox_sound (valueBox_sound coefficientBoxes_sound hm))
      (firstBox_sound hc hm j))
    (times_sound (starBox_sound (valueBox_sound hc hm)) (firstBox_sound coefficientBoxes_sound hm j))))

noncomputable def velocity (x : Fin 3 → ℂ) (k : Fin 4) : Fin 3 → ℝ :=
  let m := contactJetMonomial (heightContact x k)
  let h := direction (heightSolution x)
  (angularHessian m)⁻¹ *ᵥ angularSource h m

def velocityBox (k : Fin 4) : Fin 3 → Interval :=
  let m := contactMonomials baseBoxes k
  let h := directionBox (heightSolutionBox baseBoxes)
  mvBox (SchurIntervalMatrices.inverseBox3 S (angularHessianBox m)) (angularSourceBox h m)

theorem angularPivot (k : Fin 4) :
    let M := SchurIntervalMatrices.determinantBox3 S (angularHessianBox (contactMonomials baseBoxes k))
    0 < M.lower ∨ M.upper < 0 := by
  fin_cases k <;> decide +kernel

theorem velocityBox_sound {t : Fin 3 → ℝ} (h : jetMinorParameterBox.Encloses S t) (k : Fin 4) (i : Fin 3) :
    (velocityBox k i).Encloses S (velocity (canonicalPoint t) k i) := by
  have hm := contactMonomials_sound (baseBoxes_sound h) k
  have hd := directionBox_sound (heightSolutionBox_sound h)
  exact mvBox_sound (SchurIntervalMatrices.encloses_nonsingInv3 scale_pos (angularHessianBox_sound hm) (angularPivot k))
    (angularSourceBox_sound hd hm) i

end Tridisk.FreeCoordinate.SchurVelocity
