import Tridisk.FreeCoordinate.CayleyCharts
import Tridisk.Certificates.BernsteinCube

/-! After clearing the Cayley denominators, the scalar square bound for
the three-variable restriction reduces to an integer quartic in each chart variable. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate
open Certificates.BernsteinCube

def monomialDegree (m : Fin 9) : Fin 3 → Fin 3 := ![
  ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 2, 0],
  ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] m

def manuscriptCoefficients (d : ℤ) : Fin 9 → ℤ :=
  ![167, -407, -407, 111, 111, d, -225, 180, -180]

noncomputable def pinnedValue (c : Fin 9 → ℤ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  ∑ m, (c m : ℂ) * z₁ ^ (monomialDegree m 0).val *
      z₂ ^ (monomialDegree m 1).val * z₃ ^ (monomialDegree m 2).val

abbrev GaussianCube := Fin 5 → Fin 5 → Fin 5 → GaussianInt

noncomputable def gaussianValue (a : GaussianCube) (x y z : ℝ) : ℂ :=
  ∑ i, (∑ j, (∑ k, (a i j k : ℂ) * (z : ℂ) ^ (k : ℕ)) * (y : ℂ) ^ (j : ℕ)) *
    (x : ℂ) ^ (i : ℕ)

private theorem powerValue_re (a : GaussianCube) (x y z : ℝ) :
    powerValue (fun i j k => (a i j k).re) x y z = (gaussianValue a x y z).re := by
  simp only [powerValue, gaussianValue, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, GaussianInt.to_real_re]

private theorem sum_reverse {ι κ ν A : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [AddCommMonoid A] (f : ι → κ → ν → A) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem gaussianValue_mulAtoms (a b c : Fin 5 → GaussianInt) (x y z : ℝ) :
    gaussianValue (fun i j k => a i * b j * c k) x y z =
      lineEval a x * lineEval b y * lineEval c z := by
  simp only [gaussianValue, lineEval, GaussianInt.toComplex_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_reverse]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem gaussianValue_sum {ι : Type} [Fintype ι]
    (f : ι → GaussianCube) (x y z : ℝ) :
    gaussianValue (fun i j k => ∑ m, f m i j k) x y z =
      ∑ m, gaussianValue (f m) x y z := by
  let p (i j k : Fin 5) (m : ι) :=
    (f m i j k : ℂ) * (z : ℂ) ^ (k : ℕ) * (y : ℂ) ^ (j : ℕ) * (x : ℂ) ^ (i : ℕ)
  simp only [gaussianValue, map_sum, Finset.sum_mul]
  change (∑ i, ∑ j, ∑ k, ∑ m, p i j k m) = ∑ m, ∑ i, ∑ j, ∑ k, p i j k m
  calc
    _ = ∑ i, ∑ j, ∑ m, ∑ k, p i j k m :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ k, p i j k m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem gaussianValue_scale (s : GaussianInt) (a : GaussianCube) (x y z : ℝ) :
    gaussianValue (fun i j k => s * a i j k) x y z =
      (s : ℂ) * gaussianValue a x y z := by
  simp only [gaussianValue, GaussianInt.toComplex_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_assoc, ← Finset.mul_sum]

def pairedCube (c : Fin 9 → ℤ) (r s t : Fin 4) : GaussianCube := fun i j k =>
  ∑ m, ∑ n, (c m : GaussianInt) * (c n : GaussianInt) *
    (pairedLine r (monomialDegree m 0) (monomialDegree n 0) i *
     pairedLine s (monomialDegree m 1) (monomialDegree n 1) j *
     pairedLine t (monomialDegree m 2) (monomialDegree n 2) k)

noncomputable def clearedValue (c : Fin 9 → ℤ) (r s t : Fin 4) (x y z : ℝ) : ℂ :=
  ∑ m, (c m : ℂ) * clearedTerm r (monomialDegree m 0) x *
    clearedTerm s (monomialDegree m 1) y * clearedTerm t (monomialDegree m 2) z

theorem clearedValue_eq (c : Fin 9 → ℤ) (r s t : Fin 4) (x y z : ℝ) :
    clearedValue c r s t x y z =
      pinnedValue c (chart r x) (chart s y) (chart t z) *
        (lower x ^ 2 * lower y ^ 2 * lower z ^ 2) := by
  simp only [clearedValue, pinnedValue, clearedTerm_eq, Finset.sum_mul]
  congr 1
  ext m
  ring

theorem gaussianValue_pairedCube (c : Fin 9 → ℤ) (r s t : Fin 4) (x y z : ℝ) :
    gaussianValue (pairedCube c r s t) x y z =
      clearedValue c r s t x y z * conj (clearedValue c r s t x y z) := by
  unfold pairedCube
  rw [gaussianValue_sum]
  unfold clearedValue
  simp only [gaussianValue_sum, gaussianValue_scale, gaussianValue_mulAtoms, lineEval_paired,
    GaussianInt.toComplex_mul, map_intCast, map_sum, map_mul, map_intCast,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

def denominatorPower : Line := ![1, 0, 2, 0, 1]

def defect (c : Fin 9 → ℤ) (bound : ℤ) (r s t : Fin 4) : Cube := fun i j k =>
  bound ^ 2 * (denominatorPower i * denominatorPower j * denominatorPower k) -
    (pairedCube c r s t i j k).re

private theorem power_denominator (x : ℝ) :
    (∑ i : Fin 5, (denominatorPower i : ℝ) * x ^ (i : ℕ)) = (1 + x ^ 2) ^ 2 := by
  simp [denominatorPower, Fin.sum_univ_succ]
  ring

private theorem powerValue_denominator (b : ℤ) (x y z : ℝ) :
    powerValue (fun i j k =>
      b ^ 2 * (denominatorPower i * denominatorPower j * denominatorPower k)) x y z =
      (b : ℝ) ^ 2 * ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 * (1 + z ^ 2) ^ 2) := by
  rw [← power_denominator x, ← power_denominator y, ← power_denominator z]
  simp only [powerValue, Int.cast_mul, Int.cast_pow, Finset.sum_mul, Finset.mul_sum]
  rw [sum_reverse]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem powerValue_sub (a b : Cube) (x y z : ℝ) :
    powerValue (fun i j k => a i j k - b i j k) x y z =
      powerValue a x y z - powerValue b x y z := by
  simp only [powerValue, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem powerValue_defect (c : Fin 9 → ℤ) (bound : ℤ) (r s t : Fin 4) (x y z : ℝ) :
    powerValue (defect c bound r s t) x y z =
      ((bound : ℝ) ^ 2 - Complex.normSq (pinnedValue c (chart r x) (chart s y) (chart t z))) *
        ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 * (1 + z ^ 2) ^ 2) := by
  unfold defect
  rw [powerValue_sub, powerValue_denominator, powerValue_re, gaussianValue_pairedCube]
  have hre (w : ℂ) : (w * conj w).re = Complex.normSq w := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hre, clearedValue_eq, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    normSq_lower_sq, normSq_lower_sq, normSq_lower_sq]
  ring

end Tridisk.FreeCoordinate
