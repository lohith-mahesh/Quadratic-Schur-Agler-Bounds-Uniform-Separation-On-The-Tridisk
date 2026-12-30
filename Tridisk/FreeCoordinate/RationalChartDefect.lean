import Tridisk.FreeCoordinate.ChartDefect

/-! Rational squared thresholds for the Cayley defect, including the exact
test value at the center of one of the four contact rectangles. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators
open Certificates.BernsteinCube

def rationalDefect (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4) : Cube := fun i j k =>
  n * defect (fun _ => 0) 1 r s t i j k + d * defect c 0 r s t i j k

theorem powerValue_rationalDefect (c : Fin 9 → ℤ) (n d : ℤ)
    (r s t : Fin 4) (x y z : ℝ) :
    powerValue (rationalDefect c n d r s t) x y z =
      ((n : ℝ) - (d : ℝ) * Complex.normSq (pinnedValue c (chart r x) (chart s y) (chart t z))) *
        ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 * (1 + z ^ 2) ^ 2) := by
  have hscale (v : Cube) (m : ℤ) :
      powerValue (fun i j k => m * v i j k) x y z = (m : ℝ) * powerValue v x y z := by
    simp only [powerValue, Int.cast_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hadd (a b : Cube) :
      powerValue (fun i j k => a i j k + b i j k) x y z =
        powerValue a x y z + powerValue b x y z := by
    simp only [powerValue, Int.cast_add, add_mul, Finset.sum_add_distrib]
  unfold rationalDefect
  rw [hadd, hscale, hscale, powerValue_defect, powerValue_defect]
  norm_num [pinnedValue]
  ring

def chartInteger (r : Fin 4) (a b : ℤ) : GaussianInt :=
  turn r * ⟨b ^ 2 - a ^ 2, 2 * a * b⟩

def chartDenominator (a b : ℤ) : ℤ := b ^ 2 + a ^ 2

theorem chartFraction (r : Fin 4) (a b : ℤ) (hb : b ≠ 0) :
    chart r ((a : ℝ) / b) =
      (chartInteger r a b : ℂ) / (chartDenominator a b : ℂ) := by
  have hden : ((chartDenominator a b : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (show chartDenominator a b ≠ 0 by
      unfold chartDenominator
      have hh : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith only [hh, sq_nonneg a])
  unfold chart
  rw [div_eq_div_iff (lower_ne_zero _) hden]
  simp only [upper, lower, chartInteger, chartDenominator, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_def', map_div₀, map_intCast, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_mul, Int.cast_ofNat]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp [hb']
  ring_nf
  simp [Complex.I_sq]
  ring

def contactSampleR : Fin 3 → Fin 4 := ![1, 1, 3]
def contactSampleA : Fin 3 → ℤ := ![761187, 953139, 594216]
def contactSampleB : ℤ := 1000000

def sampleDenFactor (j : Fin 3) : ℤ := chartDenominator (contactSampleA j) contactSampleB

def sampleNumFactor (j : Fin 3) : GaussianInt :=
  chartInteger (contactSampleR j) (contactSampleA j) contactSampleB

def sampleDen : ℤ := sampleDenFactor 0 ^ 2 * sampleDenFactor 1 ^ 2 * sampleDenFactor 2 ^ 2

def sampleNum : GaussianInt :=
  ∑ m, (manuscriptCoefficients 22 m : GaussianInt) *
    (sampleNumFactor 0 ^ (monomialDegree m 0).val *
      (sampleDenFactor 0 : GaussianInt) ^ (2 - (monomialDegree m 0).val)) *
    (sampleNumFactor 1 ^ (monomialDegree m 1).val *
      (sampleDenFactor 1 : GaussianInt) ^ (2 - (monomialDegree m 1).val)) *
    (sampleNumFactor 2 ^ (monomialDegree m 2).val *
      (sampleDenFactor 2 : GaussianInt) ^ (2 - (monomialDegree m 2).val))

def sampleBoundNum : ℤ := sampleNum.re ^ 2 + sampleNum.im ^ 2
def sampleBoundDen : ℤ := sampleDen ^ 2

theorem sampleBoundDen_pos : 0 < sampleBoundDen := by decide +kernel

noncomputable def samplePoint (j : Fin 3) : ℂ :=
  chart (contactSampleR j) ((contactSampleA j : ℝ) / contactSampleB)

theorem pinnedValue_contactSample :
    pinnedValue (manuscriptCoefficients 22) (samplePoint 0) (samplePoint 1) (samplePoint 2) =
      (sampleNum : ℂ) / (sampleDen : ℂ) := by
  have hh (j : Fin 3) : (sampleDenFactor j : ℂ) ≠ 0 := by
    fin_cases j <;> norm_num [sampleDenFactor, chartDenominator, contactSampleA, contactSampleB]
  have hfrac (j : Fin 3) (a : Fin 3) :
      samplePoint j ^ (a : ℕ) * (sampleDenFactor j : ℂ) ^ 2 =
        (sampleNumFactor j : ℂ) ^ (a : ℕ) * (sampleDenFactor j : ℂ) ^ (2 - (a : ℕ)) := by
    have hbase : contactSampleB ≠ 0 := by decide
    have hchart : samplePoint j = (sampleNumFactor j : ℂ) / (sampleDenFactor j : ℂ) :=
      chartFraction _ _ _ hbase
    rw [hchart]
    fin_cases a <;> norm_num <;> field_simp [hh j] <;> ring
  have hs : (sampleDen : ℂ) ≠ 0 := by
    simp only [sampleDen, Int.cast_mul, Int.cast_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hh 0)) (pow_ne_zero _ (hh 1))) (pow_ne_zero _ (hh 2))
  rw [eq_div_iff hs]
  simp only [pinnedValue, sampleDen, sampleNum, Finset.sum_mul, map_sum, Int.cast_mul, Int.cast_pow,
    GaussianInt.toComplex_mul, map_pow, map_intCast]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc
    _ = (manuscriptCoefficients 22 m : ℂ) *
        (samplePoint 0 ^ (monomialDegree m 0).val * (sampleDenFactor 0 : ℂ) ^ 2) *
        (samplePoint 1 ^ (monomialDegree m 1).val * (sampleDenFactor 1 : ℂ) ^ 2) *
        (samplePoint 2 ^ (monomialDegree m 2).val * (sampleDenFactor 2 : ℂ) ^ 2) := by ring
    _ = _ := by simp only [hfrac]

theorem normSq_contactSample :
    Complex.normSq (pinnedValue (manuscriptCoefficients 22)
      (samplePoint 0) (samplePoint 1) (samplePoint 2)) = (sampleBoundNum : ℝ) / sampleBoundDen := by
  rw [pinnedValue_contactSample, map_div₀]
  congr 1
  · simp only [sampleBoundNum, Complex.normSq_apply, ← GaussianInt.to_real_re, ← GaussianInt.to_real_im,
      Int.cast_add, Int.cast_pow, pow_two, Int.cast_mul]
  · simp only [sampleBoundDen, Complex.normSq_apply, Complex.intCast_re, Complex.intCast_im,
      Int.cast_pow, pow_two, Int.cast_mul, mul_zero, add_zero]

end Tridisk.FreeCoordinate
