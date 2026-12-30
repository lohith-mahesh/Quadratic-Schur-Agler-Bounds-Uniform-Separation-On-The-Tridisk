import Tridisk.Certificates.ContactMinorData
import Tridisk.ContactGeometry.LocalContactAlgebra

/-! The three-dimensional contact kernel is parameterized by the real
square coefficients. The opposite mixed coefficients consist of a common
mean and a fixed multiple of the centered square coefficients. -/

namespace Tridisk.ContactGeometry

open Tridisk.Certificates
open Tridisk.Certificates.ContactMinor
open scoped Matrix

noncomputable def squareMean (a : Fin 3 → ℝ) : ℝ := (a 0 + a 1 + a 2)/3

noncomputable def contactSlope (r : ℝ) : ℝ := -(25*r-86)/(29+17*r)

noncomputable def kernelMixed (r : ℝ) (a : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  squareMean a + contactSlope r * (a j - squareMean a)

noncomputable def chartVector (r : ℝ) (a : Fin 3 → ℝ) : Fin 17 → ℝ :=
  ![0, 0, 0, 0, a 0, a 1, a 2, 2*kernelMixed r a 2,
     2*kernelMixed r a 1, 2*kernelMixed r a 0, 0, 0, 0, 0, 0, 0, 0]

noncomputable def realForm (a b : Fin 3 → ℝ) (z : Fin 3 → ℂ) : ℂ :=
  a 0 * z 0 ^ 2 + a 1 * z 1 ^ 2 + a 2 * z 2 ^ 2 +
    2 * (b 2 * (z 0 * z 1) + b 1 * (z 0 * z 2) + b 0 * (z 1 * z 2))

noncomputable def singleExceptional (w : ℂ) (k : Fin 3) (j : Fin 3) : ℂ :=
  if j = k then w else 1

theorem realForm_scale (a b : Fin 3 → ℝ) (z : Fin 3 → ℂ) (t : ℂ) :
    realForm a b (fun j => t * z j) = t^2 * realForm a b z := by
  unfold realForm
  ring

theorem realForm_equilateral (r : ℝ) (w : ℂ) (j : Fin 3) :
    realForm (fun _ => (1+r)/6) (fun _ => -1) (singleExceptional w j) =
      equilateralContactValue r w := by
  fin_cases j <;> norm_num [realForm, singleExceptional, equilateralContactValue] <;> push_cast <;> ring

theorem realForm_kernel (r : ℝ) (a : Fin 3 → ℝ) (w : ℂ) (j : Fin 3) :
    realForm a (kernelMixed r a) (singleExceptional w j) =
      (squareMean a : ℂ) * (w+2)^2 +
        ((a j - squareMean a : ℝ) : ℂ) * ((w^2-1) + (contactSlope r : ℂ)*(2*(1-w))) := by
  fin_cases j <;>
    norm_num [realForm, singleExceptional, kernelMixed, squareMean] <;> push_cast <;> ring

theorem realForm_kernel_orthogonal {r b : ℝ} (hr : r^2 = 13)
    (hb : b^2 = (7*r-23)/8) (hpos : 0 ≤ r) (a : Fin 3 → ℝ) (j : Fin 3) :
    let w := exceptionalPoint r b
    let z := singleExceptional w j
    (star (realForm (fun _ => (1+r)/6) (fun _ => -1) z) * realForm a (kernelMixed r a) z).re = 0 := by
  dsimp only
  rw [realForm_equilateral, realForm_kernel]
  obtain ⟨hm, hA, hB⟩ := equilateral_circle_identities hr hb
  let w := exceptionalPoint r b
  let Q := equilateralContactValue r w
  change (star Q * (w+2)^2).re = 0 at hm
  change (star Q * (w^2-1)).re = (25*r-86)/6 at hA
  change (star Q * (2*(1-w))).re = (29+17*r)/6 at hB
  change (star Q * _).re = 0
  have he : star Q * ((squareMean a : ℂ) * (w+2)^2 +
      ((a j - squareMean a : ℝ) : ℂ) * ((w^2-1) + (contactSlope r : ℂ)*(2*(1-w)))) =
      (squareMean a : ℂ)*(star Q*(w+2)^2) +
      ((a j - squareMean a : ℝ) : ℂ)*(star Q*(w^2-1)) +
      (((a j - squareMean a : ℝ)*contactSlope r : ℝ) : ℂ)*(star Q*(2*(1-w))) := by
    push_cast
    ring
  rw [he]
  have hreal (u : ℝ) (v : ℂ) : ((u : ℂ) * v).re = u*v.re := by simp [Complex.mul_re]
  simp only [Complex.add_re, hreal, hm, hA, hB, mul_zero, zero_add]
  have hn : (29+17*r : ℝ) ≠ 0 := by positivity
  unfold contactSlope
  field_simp [hn]
  ring

theorem rotated_orthogonal {t q k : ℂ} (h : (star q*k).re = 0) :
    (star (t*q)*(t*k)).re = 0 := by
  rw [star_mul, show star q * star t * (t*k) = (star t*t)*(star q*k) by ring, Complex.mul_re, h]
  have hi : (star t*t).im = 0 := by simp [Complex.mul_im]; ring
  rw [hi, mul_zero, zero_mul, sub_zero]

theorem eval_scalePair (p : Fin 3 → ℝ) (a : Pair) (s : Expr) :
    evalPair p (scalePair a s) = (s.eval p : ℂ) * evalPair p a := by
  apply Complex.ext <;> simp [evalPair, scalePair, IntervalExpr.eval, Complex.mul_re, Complex.mul_im, mul_comm]

theorem eval_qStarValue (p : Fin 3 → ℝ) (i : Fin 48) :
    evalPair p (qStarValue i) =
      realForm (fun _ => (1+p 0)/6) (fun _ => -1) (fun j => evalPair p (contact i j)) := by
  simp [qStarValue, contactPowers, eval_addPair, eval_mulPair, eval_scalePair, integer,
    sqrt13, IntervalExpr.eval, realForm]
  ring

theorem eval_contactEntry (p : Fin 3 → ℝ) (i : Fin 48) (j : Fin 17) :
    (contactEntry i j).eval p =
      (star (evalPair p (qStarValue i)) * evalPair p (contactBasis i j)).re := by
  change (evalPair p (mulPair (conjugate (qStarValue i)) (contactBasis i j))).re = _
  rw [eval_mulPair, eval_conjugate]

theorem real_chart_map (a : Fin 3 → ℝ) (i : Fin 48) :
    let r := exactParameters 0
    let z := fun j => evalPair exactParameters (contact i j)
    (contactMatrix *ᵥ chartVector r a) i =
      (star (realForm (fun _ => (1+r)/6) (fun _ => -1) z) *
        realForm a (kernelMixed r a) z).re := by
  dsimp only
  rw [show realForm (fun _ => (1 + exactParameters 0)/6) (fun _ => -1)
      (fun j => evalPair exactParameters (contact i j)) = _ from (eval_qStarValue _ _).symm]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, chartVector, contactMatrix,
    eval_contactEntry, contactBasis, contactPowers, realForm, eval_mulPair, pow_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private noncomputable def signedImag (i : Fin 48) : ℝ :=
  if i.val % 16 < 8 then exactParameters 1 else -exactParameters 1

private def specialIndex (i : Fin 48) : Fin 3 := ⟨i.val / 16, by omega⟩

private theorem contact_explicit (i : Fin 48) :
    let t := evalPair exactParameters (rotation ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩)
    (fun j => evalPair exactParameters (contact i j)) =
      fun j => t * singleExceptional (exceptionalPoint (Real.sqrt 13) (signedImag i))
        (specialIndex i) j := by
  dsimp only
  funext j
  rw [contact, eval_mulPair]
  congr 1
  by_cases h : j.val = i.val / 16
  · have hj : j = specialIndex i := Fin.ext h
    rw [if_pos h]
    simp [hj, singleExceptional, exceptionalPoint, signedImag, evalPair, wReal, wImag,
      sqrt13, integer, IntervalExpr.eval, exactParameters]
    by_cases ht : i.val % 16 < 8 <;> simp [ht, IntervalExpr.eval, exactParameters] <;> ring
  · have hj : j ≠ specialIndex i := fun e => h (congrArg Fin.val e)
    simp [h, hj, singleExceptional, eval_pair]
    rfl

theorem real_chart_in_kernel (a : Fin 3 → ℝ) :
    contactMatrix *ᵥ chartVector (Real.sqrt 13) a = 0 := by
  funext i
  change (contactMatrix *ᵥ chartVector (exactParameters 0) a) i = 0
  rw [real_chart_map, contact_explicit, realForm_scale, realForm_scale]
  apply rotated_orthogonal
  have hr : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
  have ha : ((Real.sqrt 13 - 7)/4)^2 ≤ 1 := by
    have h1 : 3 ≤ Real.sqrt 13 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have h2 : Real.sqrt 13 ≤ 4 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    nlinarith
  have hb : signedImag i ^ 2 = (7*Real.sqrt 13 - 23)/8 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 - ((Real.sqrt 13-7)/4)^2 by linarith)
    unfold signedImag
    split <;> simp [exactParameters] <;> nlinarith
  exact realForm_kernel_orthogonal hr hb (Real.sqrt_nonneg _) a (specialIndex i)

end Tridisk.ContactGeometry
