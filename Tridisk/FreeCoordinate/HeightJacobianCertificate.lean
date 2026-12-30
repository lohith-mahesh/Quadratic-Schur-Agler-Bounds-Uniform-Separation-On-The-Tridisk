import Tridisk.FreeCoordinate.PeakIntervalCharts
import Tridisk.FreeCoordinate.ContactSymmetry
import Tridisk.FreeCoordinate.PeakCenterGradient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The selected height-difference Jacobian is invertible throughout
the canonical peak rectangle. The certificate uses the whole rectangle,
not an approximate root of the stationarity equations. -/

namespace Tridisk.FreeCoordinate

open Certificates
open scoped ComplexConjugate

private inductive HeightExpr where
  | coord : Fin 3 → HeightExpr
  | real : ℤ → HeightExpr
  | imag : HeightExpr
  | add : HeightExpr → HeightExpr → HeightExpr
  | mul : HeightExpr → HeightExpr → HeightExpr
  | neg : HeightExpr → HeightExpr
  | bar : HeightExpr → HeightExpr

private instance : Add HeightExpr := ⟨.add⟩
private instance : Mul HeightExpr := ⟨.mul⟩
private instance : Neg HeightExpr := ⟨.neg⟩
private instance : Sub HeightExpr := ⟨fun a b => a + -b⟩

private noncomputable def HeightExpr.eval (x : Fin 3 → ℂ) : HeightExpr → ℂ
  | .coord i => x i
  | .real n => ((n : ℝ)/1000 : ℝ)
  | .imag => Complex.I
  | .add a b => eval x a + eval x b
  | .mul a b => eval x a * eval x b
  | .neg a => -eval x a
  | .bar a => conj (eval x a)

private def HeightExpr.enclose (x : Fin 3 → ComplexInterval) : HeightExpr → ComplexInterval
  | .coord i => x i
  | .real n => realInterval n 1000
  | .imag => ⟨⟨0,0⟩,⟨peakScale,peakScale⟩⟩
  | .add a b => (enclose x a).add (enclose x b)
  | .mul a b => ComplexInterval.mul peakScale (enclose x a) (enclose x b)
  | .neg a => (enclose x a).neg
  | .bar a => ⟨(enclose x a).re, (enclose x a).im.neg⟩

private theorem HeightExpr.encloses {x : Fin 3 → ℂ} {X : Fin 3 → ComplexInterval}
    (h : ∀ i, (X i).Encloses peakScale (x i)) (e : HeightExpr) :
    (e.enclose X).Encloses peakScale (e.eval x) := by
  induction e with
  | coord i => exact h i
  | real n => exact realInterval_sound n 1000 (by decide)
  | imag => simp [HeightExpr.enclose,HeightExpr.eval,ComplexInterval.Encloses,Interval.Encloses]
  | add a b ha hb => exact ComplexInterval.encloses_add ha hb
  | mul a b ha hb => exact ComplexInterval.encloses_mul peakScale_pos ha hb
  | neg a ha => exact ComplexInterval.encloses_neg ha
  | bar a ha =>
    exact ⟨ha.1,by simpa only [Complex.conj_im] using Interval.encloses_neg ha.2⟩

private def qExpr (x y z : HeightExpr) : HeightExpr :=
  .real 167 - .real 407*(x+y) + .real 111*(x*x+y*y) + .real 22*z*z -
    .real 225*x*y + .real 180*(x-y)*z

private def weight (k : Fin 4) (j : Fin 3) : HeightExpr :=
  let x := HeightExpr.coord 0
  let y := HeightExpr.coord 1
  let z := HeightExpr.coord 2
  let points := ![![x,y,z],![y,x,-z],![x.bar,y.bar,z.bar],![y.bar,x.bar,(-z).bar]]
  let a := (points k) 0
  let b := (points k) 1
  let c := (points k) 2
  let direction := ![c,HeightExpr.imag*a*c,HeightExpr.imag*c*c] j
  .real 2000 * (qExpr a b c).bar * direction

private def heightEntry (i j : Fin 3) : HeightExpr :=
  weight i.succ j - weight i.castSucc j

/-- The selected height-difference Jacobian in adjacent contact order;
the chosen coefficient directions are z₃, i z₁z₃, and i z₃². -/
noncomputable def selectedHeightJacobian (x : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ((heightEntry i j).eval x).re

/-- The canonical contact and its swap-negation and conjugation images. -/
noncomputable def heightContact (x : Fin 3 → ℂ) (k : Fin 4) : Fin 3 → ℂ :=
  ![x, ![x 1,x 0,-x 2], fun i => conj (x i), ![conj (x 1),conj (x 0),conj (-x 2)]] k

noncomputable def heightVariation (x : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  ![x 2, Complex.I*x 0*x 2,Complex.I*x 2*x 2] j

noncomputable def peakDatumValue (x : Fin 3 → ℂ) : ℂ :=
  pinnedValue (manuscriptCoefficients 22) (x 0) (x 1) (x 2) / 1000

private theorem eval_add_height (u v : HeightExpr) (x : Fin 3 → ℂ) :
    (u+v).eval x = u.eval x+v.eval x := rfl

private theorem eval_mul_height (u v : HeightExpr) (x : Fin 3 → ℂ) :
    (u*v).eval x = u.eval x*v.eval x := rfl

private theorem eval_sub_height (u v : HeightExpr) (x : Fin 3 → ℂ) :
    (u-v).eval x = u.eval x-v.eval x := by
  change u.eval x+-v.eval x = _
  rw [sub_eq_add_neg]

private theorem qExpr_evaluates (a b c : HeightExpr) (x : Fin 3 → ℂ) :
    (qExpr a b c).eval x = peakDatumValue ![a.eval x,b.eval x,c.eval x] := by
  simp [qExpr,eval_add_height,eval_mul_height,eval_sub_height,HeightExpr.eval,
    peakDatumValue,manuscriptPinned_eval]
  ring

@[simp] private theorem vectorThreeLast {A : Type*} (a b c : A) :
    (![a,b,c] : Fin 3 → A) 2 = c := rfl

private theorem weight_evaluates (x : Fin 3 → ℂ) (k : Fin 4) (j : Fin 3) :
    (weight k j).eval x = 2*conj (peakDatumValue (heightContact x k)) *
      heightVariation (heightContact x k) j := by
  fin_cases k <;> fin_cases j <;>
    norm_num [weight,heightContact,heightVariation,eval_mul_height,HeightExpr.eval,qExpr_evaluates,peakDatumValue]

theorem selectedHeightJacobian_apply (x : Fin 3 → ℂ) (i j : Fin 3) :
    selectedHeightJacobian x i j =
      (2*conj (peakDatumValue (heightContact x i.succ)) *
        heightVariation (heightContact x i.succ) j).re -
      (2*conj (peakDatumValue (heightContact x i.castSucc)) *
        heightVariation (heightContact x i.castSucc) j).re := by
  rw [selectedHeightJacobian,heightEntry,eval_sub_height,Complex.sub_re,
    weight_evaluates,weight_evaluates]

private def peakParamBox : Fin 3 → Interval :=
  ![⟨1353000000,1359000000⟩,⟨237000000,243000000⟩,⟨2542000000,2549000000⟩]

private def peakTurns : Fin 3 → Fin 4 := ![2,2,0]

private def heightEnclosure (i j : Fin 3) : Interval :=
  ((heightEntry i j).enclose (fun k => chartInterval (peakTurns k) (peakParamBox k))).re

private def determinantInterval (A : Fin 3 → Fin 3 → Interval) : Interval :=
  let m := Interval.mul peakScale
  let minor := fun i j => (m (A 1 i) (A 2 j)).sub (m (A 1 j) (A 2 i))
  ((m (A 0 0) (minor 1 2)).sub (m (A 0 1) (minor 0 2))).add (m (A 0 2) (minor 0 1))

private theorem determinantInterval_sound {A : Fin 3 → Fin 3 → Interval}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, (A i j).Encloses peakScale (M i j)) :
    (determinantInterval A).Encloses peakScale M.det := by
  have he : M.det =
      M 0 0*(M 1 1*M 2 2-M 1 2*M 2 1) -
      M 0 1*(M 1 0*M 2 2-M 1 2*M 2 0) +
      M 0 2*(M 1 0*M 2 1-M 1 1*M 2 0) := by rw [Matrix.det_fin_three]; ring
  rw [he]
  exact Interval.encloses_add
    (Interval.encloses_sub
      (Interval.encloses_mul peakScale_pos (h 0 0) (Interval.encloses_sub
        (Interval.encloses_mul peakScale_pos (h 1 1) (h 2 2))
        (Interval.encloses_mul peakScale_pos (h 1 2) (h 2 1))))
      (Interval.encloses_mul peakScale_pos (h 0 1) (Interval.encloses_sub
        (Interval.encloses_mul peakScale_pos (h 1 0) (h 2 2))
        (Interval.encloses_mul peakScale_pos (h 1 2) (h 2 0)))))
    (Interval.encloses_mul peakScale_pos (h 0 2) (Interval.encloses_sub
      (Interval.encloses_mul peakScale_pos (h 1 0) (h 2 1))
      (Interval.encloses_mul peakScale_pos (h 1 1) (h 2 0))))

private theorem determinantData : 45*peakScale < (determinantInterval heightEnclosure).lower := by
  decide +kernel

theorem selectedHeightJacobian_det_gt {t : Fin 3 → ℝ}
    (ht : ∀ i, (peakParamBox i).Encloses peakScale (t i)) :
    (45 : ℝ) < (selectedHeightJacobian (fun i => chart (peakTurns i) (t i))).det := by
  have h := determinantInterval_sound (M := selectedHeightJacobian
    (fun i => chart (peakTurns i) (t i))) fun i j =>
      ((heightEntry i j).encloses (fun k => chartInterval_sound (peakTurns k) (ht k))).1
  have hdata : (45 : ℝ)*(peakScale : ℝ) < ((determinantInterval heightEnclosure).lower : ℤ) := by
    exact_mod_cast determinantData
  exact (mul_lt_mul_left (show (0 : ℝ) < (peakScale : ℝ) by exact_mod_cast peakScale_pos)).mp
    (by simpa only [mul_comm (45 : ℝ)] using hdata.trans_le h.1)


private def heightCenterBox : Fin 3 → Interval :=
  ![⟨1355977833,1355977836⟩,⟨239928107,239928110⟩,⟨2545351990,2545351993⟩]

private def tightHeightEnclosure (i j : Fin 3) : Interval :=
  ((heightEntry i j).enclose (fun k => chartInterval (peakTurns k) (heightCenterBox k))).re

private theorem tightDeterminantData :
    4730*peakScale < 100*(determinantInterval tightHeightEnclosure).lower ∧
      100*(determinantInterval tightHeightEnclosure).upper < 4732*peakScale := by
  decide +kernel

/-- The printed determinant enclosure on the tiny canonical maximum
neighborhood. The broad-rectangle certificate supplies a separate
positivity check without assuming the center localization. -/
theorem selectedHeightJacobian_det_interval {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i-peakRationalCenter i| < 1/(10^55 : ℝ)) :
    let det := (selectedHeightJacobian (fun i => chart (peakTurns i) (t i))).det
    (473/10 : ℝ) < det ∧ det < (1183/25 : ℝ) := by
  have hs : (0 : ℝ) < peakScale := by exact_mod_cast peakScale_pos
  have hb i : (heightCenterBox i).Encloses peakScale (t i) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (ht i)
    have hl' : peakRationalCenter i-1/10^55 ≤ t i := by linarith only [hl]
    have hu' : t i ≤ peakRationalCenter i+1/10^55 := by linarith only [hu]
    have hc : ((heightCenterBox i).lower : ℝ) ≤ peakScale*(peakRationalCenter i-1/10^55) := by
      fin_cases i <;> norm_num [heightCenterBox,peakScale,peakRationalCenter]
    have hd : (peakScale : ℝ)*(peakRationalCenter i+1/10^55) ≤ (heightCenterBox i).upper := by
      fin_cases i <;> norm_num [heightCenterBox,peakScale,peakRationalCenter]
    exact ⟨hc.trans (mul_le_mul_of_nonneg_left hl' hs.le),(mul_le_mul_of_nonneg_left hu' hs.le).trans hd⟩
  have h := determinantInterval_sound (A := tightHeightEnclosure) (M := selectedHeightJacobian
    (fun i => chart (peakTurns i) (t i))) fun i j =>
      ((heightEntry i j).encloses (fun k => chartInterval_sound (peakTurns k) (hb k))).1
  have hl : 4730*(peakScale : ℝ) < 100*(determinantInterval tightHeightEnclosure).lower := by
    exact_mod_cast tightDeterminantData.1
  have hu : 100*((determinantInterval tightHeightEnclosure).upper : ℝ) < 4732*peakScale := by
    exact_mod_cast tightDeterminantData.2
  dsimp only
  constructor
  · apply (mul_lt_mul_left hs).mp
    linarith only [hl,h.1]
  · apply (mul_lt_mul_left hs).mp
    linarith only [hu,h.2]

end Tridisk.FreeCoordinate
