import Tridisk.Certificates.ContactMinorEntries
import Tridisk.Certificates.ContactMinorEstimate

/-! An outward-rounded exact certificate for the contact minor. Its inputs
are three radical enclosures; no floating-point arithmetic is used. -/

namespace Tridisk.Certificates.ContactMinor

open Finset
open scoped Matrix

private theorem sqrt_between {l u a : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hl' : l ^ 2 ≤ a) (hu' : a ≤ u ^ 2) : l ≤ Real.sqrt a ∧ Real.sqrt a ≤ u := by
  have ha : 0 ≤ a := (sq_nonneg l).trans hl'
  have hs := Real.sq_sqrt ha
  have hz := Real.sqrt_nonneg a
  exact ⟨(sq_le_sq₀ hl hz).1 (by linarith), (sq_le_sq₀ hz hu).1 (by linarith)⟩

theorem exactParameters_enclosed : parameterBox.Encloses scale exactParameters := by
  have hr : (360555127546398 / 100000000000000 : ℝ) ≤ Real.sqrt 13 ∧
      Real.sqrt 13 ≤ (360555127546399 / 100000000000000 : ℝ) :=
    sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hi : (52901546861218 / 100000000000000 : ℝ) ≤
      Real.sqrt (1 - ((Real.sqrt 13 - 7) / 4)^2) ∧
      Real.sqrt (1 - ((Real.sqrt 13 - 7) / 4)^2) ≤
        (52901546861222 / 100000000000000 : ℝ) := by
    have hs : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
    have hiFormula : 1 - ((Real.sqrt 13 - 7) / 4)^2 = (7 * Real.sqrt 13 - 23) / 8 := by
      nlinarith
    rw [hiFormula]
    apply sqrt_between <;> norm_num at * <;> linarith [hr.1, hr.2]
  have hh : (70710678118654 / 100000000000000 : ℝ) ≤ Real.sqrt (1/2) ∧
      Real.sqrt (1/2) ≤ (70710678118655 / 100000000000000 : ℝ) :=
    sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h : Real.sqrt (1/2) = Real.sqrt 2 / 2 := by
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
    have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h₃ : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) h₃).mp
    nlinarith
  intro i
  fin_cases i <;>
    simp [Interval.Encloses, exactParameters, parameterBox, scale] <;>
    constructor <;> linarith [hr.1, hr.2, hi.1, hi.2, hh.1, hh.2, h]

private theorem sum_list_ofFn {n : ℕ} (f : Fin n → ℤ) : (List.ofFn f).sum = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

private def addIntervals : (n : ℕ) → (Fin n → Interval) → Interval
  | 0, _ => ⟨0, 0⟩
  | n+1, xs => (addIntervals n (fun i => xs i.castSucc)).add (xs (Fin.last n))

private theorem addIntervals_encloses {n : ℕ} {u : Fin n → ℝ} {a : Fin n → Interval}
    (h : ∀ i, (a i).Encloses scale (u i)) :
    (addIntervals n a).Encloses scale (∑ i, u i) := by
  induction n with
  | zero => simp [addIntervals, Interval.Encloses]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact Interval.encloses_add (ih fun i => h i.castSucc) (h (Fin.last n))

private def inverseEntryInterval (i j : Fin 14) : Interval :=
  Interval.encloseRational scale (inverseNumerator i j) 1000

private def residualInterval (i j : Fin 14) : Interval :=
  (Interval.encloseRational scale (if i = j then 1 else 0) 1).sub
    (addIntervals 14 fun k => Interval.mul scale (inverseEntryInterval i k) (entryIntervals k j))

private theorem residualEnclosed (i j : Fin 14) :
    (residualInterval i j).Encloses scale ((1 - approximateInverse * minor) i j) := by
  have hs : 0 < scale := by decide
  have hsum :
      Interval.Encloses
        (addIntervals 14 fun k => Interval.mul scale (inverseEntryInterval i k) (entryIntervals k j))
        scale (∑ k, approximateInverse i k * minor k j) := by
    apply addIntervals_encloses
    intro k
    exact Interval.encloses_mul hs
      (Interval.encloses_rational scale (inverseNumerator i k) 1000 (by decide))
      (IntervalExpr.enclosure_sound (contactEntry (rows k) (columns j)) hs
        exactParameters_enclosed (entryIntervals_checked k j))
  have hd : (Interval.encloseRational scale (if i = j then 1 else 0) 1).Encloses
      scale ((1 : Matrix (Fin 14) (Fin 14) ℝ) i j) := by
    have h := Interval.encloses_rational scale (if i = j then 1 else 0) 1 (by decide)
    by_cases e : i = j <;> simpa [e, Matrix.one_apply] using h
  exact Interval.encloses_sub hd (by simpa only [Matrix.mul_apply] using hsum)

private def absCap (a : Interval) : ℤ := max a.upper (-a.lower)

private def rowCap (i : Fin 14) : ℤ := (List.ofFn fun j => absCap (residualInterval i j)).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem residualChecked (i : Fin 14) : rowCap i ≤ 5100000000000 := by
  fin_cases i <;> decide

theorem residualRowBound (i : Fin 14) :
    ∑ j, |(1 - approximateInverse * minor) i j| ≤ (51/1000 : ℝ) := by
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  let cap : Fin 14 → ℤ := fun j => absCap (residualInterval i j)
  have hc (j : Fin 14) : (scale : ℝ) * |(1 - approximateInverse * minor) i j| ≤ cap j := by
    have ha := residualEnclosed i j
    simp only [cap, absCap, Int.cast_max, Int.cast_neg]
    rw [← abs_of_pos hs, ← abs_mul, abs_le]
    exact ⟨(neg_le_neg (le_max_right _ _)).trans (by linarith only [ha.1]),
      ha.2.trans (le_max_left _ _)⟩
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sum]
  calc
    _ ≤ ∑ j, (cap j : ℝ) := sum_le_sum fun j _ => hc j
    _ ≤ (scale : ℝ) * (51/1000 : ℝ) := by
      rw [← Int.cast_sum]
      have h := residualChecked i
      rw [rowCap, sum_list_ofFn] at h
      have h' : ((∑ j, cap j : ℤ) : ℝ) ≤ 5100000000000 := by exact_mod_cast h
      norm_num [scale]
      simpa only [Int.cast_sum] using h'

private theorem inverseNumerator_checked (i : Fin 14) :
    (List.ofFn fun j => |inverseNumerator i j|).sum ≤ 1344 := by
  fin_cases i <;> decide

theorem inverseRowBound (i : Fin 14) :
    ∑ j, |approximateInverse i j| ≤ (1344/1000 : ℝ) := by
  have h := inverseNumerator_checked i
  rw [sum_list_ofFn] at h
  simp only [approximateInverse, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 1000 by norm_num), ← sum_div]
  have hh : ∑ j, |(inverseNumerator i j : ℝ)| ≤ 1344 := by
    exact_mod_cast h
  exact (div_le_div_iff_of_pos_right (by norm_num)).2 hh

theorem minor_vector_bound (x : Fin 14 → ℝ) : maxAbs x ≤ (71/50) * maxAbs (minor *ᵥ x) := by
  have h := residual_estimate inverseRowBound residualRowBound x
  have h0 := maxAbs_nonneg (minor *ᵥ x)
  linarith

theorem minor_injective : Function.Injective (fun x => minor *ᵥ x) := by
  change Function.Injective minor.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change minor *ᵥ x = 0 at hx
  apply maxAbs_eq_zero
  apply le_antisymm _ (maxAbs_nonneg x)
  simpa [hx, maxAbs_zero] using minor_vector_bound x

theorem minor_surjective : Function.Surjective (fun x => minor *ᵥ x) := by
  change Function.Surjective minor.mulVecLin
  exact LinearMap.injective_iff_surjective.mp minor_injective

theorem solve_minor (y : Fin 14 → ℝ) :
    ∃ x, minor *ᵥ x = y ∧ maxAbs x ≤ (71/50) * maxAbs y := by
  obtain ⟨x, hx⟩ := minor_surjective y
  exact ⟨x, hx, hx ▸ minor_vector_bound x⟩

end Tridisk.Certificates.ContactMinor
