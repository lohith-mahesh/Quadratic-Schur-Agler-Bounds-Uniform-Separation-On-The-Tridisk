import Tridisk.FreeCoordinate.RationalChartDefect

/-! Exact tensor interpolation for checking the integer chart tables
against small-integer evaluations instead of Gaussian coefficient expansion. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators
open Certificates.BernsteinCube

def sampleLine (a : Line) (i : Fin 5) : ℤ := ∑ j, a j * (i.val : ℤ) ^ (j : ℕ)

def inverseSample (a : Line) : Line := ![
  24 * a 0,
  -50 * a 0 + 96 * a 1 - 72 * a 2 + 32 * a 3 - 6 * a 4,
  35 * a 0 - 104 * a 1 + 114 * a 2 - 56 * a 3 + 11 * a 4,
  -10 * a 0 + 36 * a 1 - 48 * a 2 + 28 * a 3 - 6 * a 4,
  a 0 - 4 * a 1 + 6 * a 2 - 4 * a 3 + a 4]

theorem inverse_sample (a : Line) (i : Fin 5) : inverseSample (sampleLine a) i = 24 * a i := by
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  have hs3 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
  have hs4 : ((2 : Fin 3).succ).succ = (4 : Fin 5) := rfl
  fin_cases i <;> norm_num [inverseSample, sampleLine, Fin.sum_univ_succ, h3, h4, hs3, hs4] <;> ring_nf <;> rfl

theorem sampleLine_injective : Function.Injective sampleLine := by
  intro a b h
  funext i
  have he := congrArg (fun v => inverseSample v i) h
  change inverseSample (sampleLine a) i = inverseSample (sampleLine b) i at he
  rw [inverse_sample, inverse_sample] at he
  omega

def sampleCube (a : Cube) : Cube :=
  transformX sampleLine (transformY sampleLine (transformZ sampleLine a))

theorem sampleCube_injective : Function.Injective sampleCube := by
  intro a b h
  have hX (j k : Fin 5) :
      (fun i => transformY sampleLine (transformZ sampleLine a) i j k) =
        fun i => transformY sampleLine (transformZ sampleLine b) i j k :=
    sampleLine_injective (funext fun i => congrFun (congrFun (congrFun h i) j) k)
  have hY (i k : Fin 5) :
      (fun j => transformZ sampleLine a i j k) = fun j => transformZ sampleLine b i j k :=
    sampleLine_injective (funext fun j => congrFun (hX j k) i)
  funext i j
  apply sampleLine_injective
  funext k
  exact congrFun (hY i k) j

def sampleTable (a : Dense) : Dense :=
  let z := Dense.ofCube (transformZ sampleLine a.toCube)
  let y := Dense.ofCube (transformY sampleLine z.toCube)
  Dense.ofCube (transformX sampleLine y.toCube)

theorem sampleTable_toCube (a : Dense) : (sampleTable a).toCube = sampleCube a.toCube := by
  simp [sampleTable, sampleCube]

theorem sampleCube_real (a : Cube) (i j k : Fin 5) :
    (sampleCube a i j k : ℝ) = powerValue a i.val j.val k.val := by
  simp [sampleCube, transformX, transformY, transformZ, sampleLine, powerValue]

def clearedTermInt (r : Fin 4) (d : Fin 3) (n : ℤ) : GaussianInt :=
    turn r ^ (d : ℕ) * (⟨1, n⟩ : GaussianInt) ^ (d : ℕ) *
      (⟨1, -n⟩ : GaussianInt) ^ (2 - (d : ℕ))

theorem clearedTermInt_cast (r : Fin 4) (d : Fin 3) (n : ℤ) :
    (clearedTermInt r d n : ℂ) = clearedTerm r d n := by
  simp [clearedTermInt, clearedTerm, upper, lower, GaussianInt.toComplex_def', mul_comm, sub_eq_add_neg]

def clearedValueInt (c : Fin 9 → ℤ) (r s t : Fin 4) (x y z : ℤ) : GaussianInt :=
  ∑ m, (c m : GaussianInt) * clearedTermInt r (monomialDegree m 0) x *
    clearedTermInt s (monomialDegree m 1) y * clearedTermInt t (monomialDegree m 2) z

theorem clearedValueInt_cast (c : Fin 9 → ℤ) (r s t : Fin 4) (x y z : ℤ) :
    (clearedValueInt c r s t x y z : ℂ) = clearedValue c r s t x y z := by
  simp [clearedValueInt, clearedValue, map_sum, GaussianInt.toComplex_mul, map_intCast,
    clearedTermInt_cast]

def rationalDefectAtInteger (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4) (x y z : ℤ) : ℤ :=
  let w := clearedValueInt c r s t x y z
  n * ((1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 * (1 + z ^ 2) ^ 2) -
    d * (w.re ^ 2 + w.im ^ 2)

theorem rationalDefectAtInteger_real (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4)
    (x y z : ℤ) :
    (rationalDefectAtInteger c n d r s t x y z : ℝ) = powerValue (rationalDefect c n d r s t) x y z := by
  unfold rationalDefectAtInteger
  push_cast
  simp only [GaussianInt.to_real_re, GaussianInt.to_real_im]
  rw [← show ∀ w : ℂ, Complex.normSq w = w.re ^ 2 + w.im ^ 2 from
    fun w => by simp [Complex.normSq_apply, pow_two]]
  rw [clearedValueInt_cast, clearedValue_eq, powerValue_rationalDefect, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_mul, normSq_lower_sq, normSq_lower_sq, normSq_lower_sq]
  ring

theorem sampleCube_rationalDefect (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4) :
    sampleCube (rationalDefect c n d r s t) =
      fun i j k => rationalDefectAtInteger c n d r s t i.val j.val k.val := by
  funext i j k
  exact_mod_cast ((sampleCube_real (rationalDefect c n d r s t) i j k).trans
    (rationalDefectAtInteger_real c n d r s t i.val j.val k.val).symm)

def rationalTableMatches (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4) (a : Dense) : Prop :=
  (Dense.ofCube (fun i j k => rationalDefectAtInteger c n d r s t i.val j.val k.val)).table =
    (sampleTable a).table

instance (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4) (a : Dense) :
    Decidable (rationalTableMatches c n d r s t a) := by
  unfold rationalTableMatches
  infer_instance

theorem rationalTableMatches_sound (c : Fin 9 → ℤ) (n d : ℤ) (r s t : Fin 4)
    (a : Dense) (h : rationalTableMatches c n d r s t a) : a.toCube = rationalDefect c n d r s t := by
  have h₁ := congrArg Dense.toCube (congrArg Dense.mk h)
  change (Dense.ofCube (fun i j k => rationalDefectAtInteger c n d r s t i.val j.val k.val)).toCube =
      (sampleTable a).toCube at h₁
  simp only [Dense.toCube_ofCube, sampleTable_toCube] at h₁
  rw [← sampleCube_rationalDefect] at h₁
  exact (sampleCube_injective h₁).symm

end Tridisk.FreeCoordinate
