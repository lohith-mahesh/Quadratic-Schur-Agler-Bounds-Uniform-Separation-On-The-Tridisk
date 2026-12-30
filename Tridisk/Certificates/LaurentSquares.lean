import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A finite Laurent sum-of-squares certificate on the three-torus.
The only nonzero error allowed in the coefficient match is controlled
by the integer ℓ¹ norm of its Fourier spectrum. -/

namespace Tridisk.Certificates.LaurentSquares

open Complex
open scoped BigOperators ComplexConjugate

abbrev Exponent := ℕ × ℕ × ℕ
abbrev Frequency := ℤ × ℤ × ℤ
abbrev Spectrum := Frequency →₀ ℤ

def difference (a b : Exponent) : Frequency :=
  (a.1 - (b.1 : ℤ), a.2.1 - (b.2.1 : ℤ), a.2.2 - (b.2.2 : ℤ))

noncomputable def monomial (x y z : ℂ) (a : Exponent) : ℂ :=
  x ^ a.1 * y ^ a.2.1 * z ^ a.2.2

noncomputable def character (x y z : ℂ) (w : Frequency) : ℂ :=
  x ^ w.1 * y ^ w.2.1 * z ^ w.2.2

theorem character_norm {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (w : Frequency) : ‖character x y z w‖ = 1 := by
  simp [character, Complex.norm_mul, Complex.norm_zpow, hx, hy, hz]

private theorem zpow_difference_term {x : ℂ} (hx : ‖x‖ = 1) (a b : ℕ) :
    x ^ ((a : ℤ) - b) = x ^ a * conj (x ^ b) := by
  have hn : Complex.normSq x = 1 := by rw [← Complex.norm_mul_self_eq_normSq, hx, one_mul]
  have hi : x⁻¹ = conj x := by simp [Complex.inv_def, hn]
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hx
  rw [zpow_sub₀ hx₀, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, hi, map_pow]

theorem character_difference {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (a b : Exponent) : character x y z (difference a b) =
      monomial x y z a * conj (monomial x y z b) := by
  simp only [character, difference, zpow_difference_term hx,
    zpow_difference_term hy, zpow_difference_term hz, monomial, map_mul]
  ring

noncomputable def evaluation (x y z : ℂ) : Spectrum →+ ℂ :=
  Finsupp.liftAddHom (fun w =>
    { toFun := fun k => (k : ℂ) * character x y z w
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul] })

theorem evaluation_single (x y z : ℂ) (ν : Frequency) (c : ℤ) :
    evaluation x y z (Finsupp.single ν c) = (c : ℂ) * character x y z ν := by
  rw [evaluation, Finsupp.liftAddHom_apply_single]
  rfl

def spectrumAbsSum (P : Spectrum) : ℤ := P.sum fun _ c => |c|

theorem evaluation_bound {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (P : Spectrum) : ‖evaluation x y z P‖ ≤ (spectrumAbsSum P : ℝ) := by
  rw [evaluation, Finsupp.liftAddHom_apply]
  unfold spectrumAbsSum Finsupp.sum
  refine (norm_sum_le _ _).trans_eq ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change ‖(P ν : ℂ) * character x y z ν‖ = ((|P ν| : ℤ) : ℝ)
  rw [Complex.norm_mul, character_norm hx hy hz, mul_one, Complex.norm_intCast, Int.cast_abs]

variable {ι : Type*} [Fintype ι]

noncomputable def evalCoefficients (a : ι → Exponent) (c : ι → ℤ) (x y z : ℂ) : ℂ :=
  ∑ i, (c i : ℂ) * monomial x y z (a i)

noncomputable def squareSpectrum (a : ι → Exponent) (c : ι → ℤ) : Spectrum :=
  ∑ i, ∑ j, Finsupp.single (difference (a i) (a j)) (c i * c j)

theorem evaluation_squareSpectrum {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (a : ι → Exponent) (c : ι → ℤ) :
    evaluation x y z (squareSpectrum a c) = (Complex.normSq (evalCoefficients a c x y z) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  simp only [squareSpectrum, evalCoefficients, map_sum, evaluation_single, Int.cast_mul,
    character_difference hx hy hz, map_mul, map_intCast]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {κ : Type*} [Fintype κ] {τ : Type*} [Fintype τ]

noncomputable def squareResidual (a : ι → Exponent) (c : ι → ℤ) (b : κ → Exponent)
    (f : τ → κ → ℤ) (bound : ℤ) : Spectrum :=
  Finsupp.single (0, 0, 0) (bound ^ 2) - squareSpectrum a c - ∑ j, squareSpectrum b (f j)

theorem bound_of_residual_norm {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (a : ι → Exponent) (c : ι → ℤ) (b : κ → Exponent)
    (f : τ → κ → ℤ) (B U : ℤ) (E : ℝ)
    (hr : ‖evaluation x y z (squareResidual a c b f B)‖ ≤ E)
    (hstrict : E < (U : ℝ) ^ 2 - (B : ℝ) ^ 2) :
    ‖evalCoefficients a c x y z‖ ^ 2 < (U : ℝ) ^ 2 := by
  have he : evaluation x y z (squareResidual a c b f B) =
      ((B : ℂ) ^ 2 - (Complex.normSq (evalCoefficients a c x y z) : ℂ)) -
        ∑ j, (Complex.normSq (evalCoefficients b (f j) x y z) : ℂ) := by
    simp [squareResidual, evaluation_single, character, evaluation_squareSpectrum hx hy hz]
  have hneg : (-evaluation x y z (squareResidual a c b f B)).re ≤ E :=
    (Complex.re_le_norm _).trans (by simpa only [norm_neg] using hr)
  rw [he] at hneg
  have hB : ((B : ℂ) ^ 2).re = (B : ℝ) ^ 2 := by simp [pow_two, Complex.mul_re]
  simp only [Complex.neg_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re, hB] at hneg
  have he₀ : (0 : ℝ) ≤ ∑ j, Complex.normSq (evalCoefficients b (f j) x y z) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [pow_two, Complex.norm_mul_self_eq_normSq]
  linarith only [hneg, he₀, hstrict]

end Tridisk.Certificates.LaurentSquares
