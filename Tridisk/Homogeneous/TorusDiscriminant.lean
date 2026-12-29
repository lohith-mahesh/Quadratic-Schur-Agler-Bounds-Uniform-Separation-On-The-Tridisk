import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The degree-three discriminant inequality used for the symmetric witnesses. -/

namespace Tridisk

open ComplexConjugate

/-- With product one, conjugation turns the sum into the sum of pair products. -/
theorem conj_sum_eq_pair_sum {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    conj (x + y + z) = x * y + x * z + y * z := by
  have unit_mul_conj (w : ℂ) (hw : ‖w‖ = 1) : w * conj w = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
    norm_num
  have hx' := unit_mul_conj x hx
  have hy' := unit_mul_conj y hy
  have hz' := unit_mul_conj z hz
  have a : conj x = y * z := by linear_combination conj x * (-hp) + (y * z) * hx'
  have b : conj y = x * z := by linear_combination conj y * (-hp) + (x * z) * hy'
  have c : conj z = x * y := by linear_combination conj z * (-hp) + (x * y) * hz'
  simp only [map_add, a, b, c]
  ring

private def vandermonde (x y z : ℂ) : ℂ := (x - y) * (x - z) * (y - z)

/-- The Vandermonde product is purely imaginary on the product-one torus. -/
theorem conj_vandermonde {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    conj (vandermonde x y z) = -vandermonde x y z := by
  have unit_mul_conj (w : ℂ) (hw : ‖w‖ = 1) : w * conj w = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
    norm_num
  have hx' := unit_mul_conj x hx
  have hy' := unit_mul_conj y hy
  have hz' := unit_mul_conj z hz
  have a : conj x = y * z := by linear_combination conj x * (-hp) + (y * z) * hx'
  have b : conj y = x * z := by linear_combination conj y * (-hp) + (x * z) * hy'
  have c : conj z = x * y := by linear_combination conj z * (-hp) + (x * y) * hz'
  simp only [vandermonde, map_mul, map_sub, a, b, c]
  linear_combination -((x - y) * (x - z) * (y - z)) * hp

/-- The polynomial discriminant is nonpositive in this normalization. -/
theorem torus_discriminant_nonpos {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    let s := x + y + z
    (‖s‖ ^ 2) ^ 2 + 18 * ‖s‖ ^ 2 - 27 - 8 * (s ^ 3).re ≤ 0 := by
  dsimp
  let s := x + y + z
  change (‖s‖ ^ 2) ^ 2 + 18 * ‖s‖ ^ 2 - 27 - 8 * (s ^ 3).re ≤ 0
  have hs : conj s = x * y + x * z + y * z := conj_sum_eq_pair_sum hx hy hz hp
  have hd :
      vandermonde x y z ^ 2 =
        (s * conj s) ^ 2 + 18 * (s * conj s) - 27 - 4 * (s ^ 3 + conj s ^ 3) := by
    rw [hs]
    dsimp [s, vandermonde]
    have h : (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 =
        ((x + y + z) * (x * y + x * z + y * z)) ^ 2
        + 18 * (x + y + z) * (x * y + x * z + y * z) * (x * y * z)
        - 27 * (x * y * z) ^ 2
        - 4 * ((x + y + z) ^ 3 * (x * y * z) + (x * y + x * z + y * z) ^ 3) := by ring
    calc
      _ = (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 := by ring
      _ = _ := by rw [h, hp]; ring
  have hconj := conj_vandermonde hx hy hz hp
  have hneg : (vandermonde x y z ^ 2).re ≤ 0 := by
    have h := Complex.mul_conj (vandermonde x y z)
    rw [hconj] at h
    have h' : vandermonde x y z ^ 2 = -(Complex.normSq (vandermonde x y z) : ℂ) := by
      linear_combination -h
    rw [h']
    simp [Complex.normSq_nonneg]
  have hs' : s * conj s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.sq_norm]
  rw [hs', ← map_pow] at hd
  have hreal := congrArg Complex.re hd
  rw [← Complex.ofReal_pow] at hreal
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.re_ofNat, Complex.mul_re, Complex.conj_re, Complex.ofReal_im, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero] at hreal
  linarith

end Tridisk
