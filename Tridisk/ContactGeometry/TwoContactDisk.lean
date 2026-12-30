import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two point interpolation on the disk

An explicit contractive quadratic realizes two prescribed boundary values.
The geometric assumptions say that the half-angle displacement lies in the
admissible arc of the pair of input points.
-/

namespace Tridisk.ContactGeometry

open Complex
open scoped ComplexConjugate

/-- A contractive real-coefficient quadratic takes the conjugate input
points with coordinates `(x, ±y)` to the outputs `(u, ±v)`. -/
theorem exists_diskQuadratic_interpolation
    (x y u v : ℝ) (hy : y ≠ 0)
    (ha : x ^ 2 + y ^ 2 = 1) (hb : u ^ 2 + v ^ 2 = 1)
    (hm : 0 < u * x + v * y) (hD : |u * y - v * x| ≤ |y|) :
    ∃ a b c : ℝ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ ≤ 1) ∧
      (∀ σ : ℝ, σ ^ 2 = 1 →
        (a : ℂ) + (b : ℂ) * (⟨x, σ * y⟩ : ℂ) +
          (c : ℂ) * (⟨x, σ * y⟩ : ℂ) ^ 2 = ⟨u, σ * v⟩) := by
  let D := (u * y - v * x) / y
  let L := v / y
  let m := u * x + v * y
  let k := D ^ 2 * x / m
  let B := (k - D) / 2
  have hDy : D * y = u * y - v * x := div_mul_cancel₀ _ hy
  have hLy : L * y = v := div_mul_cancel₀ _ hy
  have hkm : k * m = D ^ 2 * x := div_mul_cancel₀ _ hm.ne'
  have hD' : |D| ≤ 1 := by
    dsimp [D]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hy), one_mul]
    exact hD
  have hd2 : D ^ 2 ≤ 1 := by
    have ht := mul_nonneg
      (show 0 ≤ 1 - |D| by linarith) (show 0 ≤ 1 + |D| by positivity)
    nlinarith [sq_abs D]
  have hxL : L + D * x = m := by
    apply (mul_right_cancel₀ hy)
    dsimp [m]
    linear_combination hLy + x * hDy - v * ha
  have hmd : m ^ 2 + D ^ 2 * (1 - x ^ 2) = 1 := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, ← mul_pow, hDy]
    dsimp [m]
    linear_combination (u ^ 2 + v ^ 2) * ha + hb
  have hdle : D ^ 2 * x ^ 2 ≤ m ^ 2 := by linarith
  have hkk : k ^ 2 ≤ D ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hdle (sq_nonneg D)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
    calc
      k ^ 2 * m ^ 2 = (k * m) ^ 2 := (mul_pow k m 2).symm
      _ = D ^ 2 * (D ^ 2 * x ^ 2) := by rw [hkm]; ring
      _ ≤ D ^ 2 * m ^ 2 := hp
  let a := D + B
  let b := L - 2 * B * x
  have hab : a + B = k := by dsimp [a, B]; ring
  have hab' : B - a = -D := by dsimp [a]; ring
  have hb' : b + k * x = m := by
    calc
      b + k * x = L + D * x := by dsimp [b, B]; ring
      _ = m := hxL
  refine ⟨a, b, B, ?_, ?_⟩
  · intro z hz
    let w : ℂ := conj z
    have hw : ‖w‖ = 1 := by simpa [w] using hz
    have hzn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    have hzz : z * w = 1 := by simp [w, Complex.mul_conj, hzn]
    have hwprod : ((a : ℂ) + (b : ℂ) * z + (B : ℂ) * z ^ 2) * w =
        (a : ℂ) * w + (b : ℂ) + (B : ℂ) * z := by
      calc
        _ = (a : ℂ) * w + (b : ℂ) * (z * w) + (B : ℂ) * z * (z * w) := by ring
        _ = _ := by simp [hzz]
    have hRe : (((a : ℂ) * w + (b : ℂ) + (B : ℂ) * z) : ℂ).re =
        m + k * (z.re - x) := by
      simp [w, Complex.add_re, Complex.mul_re]
      calc
        a * z.re + b + B * z.re = b + (a + B) * z.re := by ring
        _ = m + k * (z.re - x) := by rw [hab, ← hb']; ring
    have hIm : (((a : ℂ) * w + (b : ℂ) + (B : ℂ) * z) : ℂ).im = -D * z.im := by
      simp [w, Complex.add_im, Complex.mul_im]
      calc
        -(a * z.im) + B * z.im = (B - a) * z.im := by ring
        _ = _ := by rw [hab']; ring
    have hy2 : z.im ^ 2 = 1 - z.re ^ 2 := by
      rw [Complex.normSq_apply] at hzn
      nlinarith
    have hbound : ‖((a : ℂ) * w + (b : ℂ) + (B : ℂ) * z)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hRe, hIm, ← pow_two, ← pow_two,
        mul_pow, neg_sq, hy2]
      calc
        (m + k * (z.re - x)) ^ 2 + D ^ 2 * (1 - z.re ^ 2)
            = 1 + (k ^ 2 - D ^ 2) * (z.re - x) ^ 2 := by
                linear_combination hmd + 2 * (z.re - x) * hkm
        _ ≤ 1 := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hkk)
                                  (sq_nonneg (z.re - x)))
    have htarget := hbound
    rw [← hwprod, norm_mul, hw, mul_one] at htarget
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using htarget)
  · intro σ hσ
    have hreal : a + b * x + B * (x*x - (σ*y)*(σ*y)) = u := by
      have hs : (σ * y) * (σ * y) = y ^ 2 := by
        rw [← pow_two, mul_pow, hσ, one_mul]
      rw [hs]
      dsimp [a, b]
      have haux : D + L * x = u := by
        apply (mul_right_cancel₀ hy)
        linear_combination hDy + x * hLy
      linear_combination haux - B * ha
    have himag : b * (σ*y) + B * (x*(σ*y) + (σ*y)*x) = σ*v := by
      dsimp [b]
      linear_combination σ * hLy
    apply Complex.ext
    · simpa [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im] using hreal
    · simpa [pow_two, Complex.add_im, Complex.mul_re, Complex.mul_im] using himag

/-- Complex conjugation gives the inverse of a unit complex number. -/
theorem mul_conj_eq_one_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private theorem re_im_sq_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  nlinarith

private theorem norm_eq_one_of_sq {z w : ℂ} (h : z ^ 2 = w) (hw : ‖w‖ = 1) :
    ‖z‖ = 1 := by
  have H := congrArg (fun a : ℂ => ‖a‖) h
  simp only [norm_pow, hw] at H
  nlinarith [norm_nonneg z]

private theorem exists_unit_sq (w : ℂ) : ∃ z : ℂ, z ^ 2 = w :=
  IsAlgClosed.exists_pow_nat_eq w (n := 2) (by decide)

/-- Choose the square root of a nonidentity circle point in the upper
half-plane, without choosing a global branch of the argument. -/
theorem exists_unitRoot_im_pos (w : ℂ) (hw : ‖w‖ = 1) (hw' : w ≠ 1) :
    ∃ z : ℂ, z ^ 2 = w ∧ ‖z‖ = 1 ∧ 0 < z.im := by
  obtain ⟨z, hz⟩ := exists_unit_sq w
  have hn := norm_eq_one_of_sq hz hw
  have him : z.im ≠ 0 := by
    intro H
    apply hw'
    rw [← hz, pow_two]
    have hh := re_im_sq_eq_one hn
    apply Complex.ext
    · simp [Complex.mul_re, H]
      nlinarith
    · simp [Complex.mul_im, H]
  by_cases h : 0 < z.im
  · exact ⟨z, hz, hn, h⟩
  · refine ⟨-z, ?_, by simpa using hn, ?_⟩
    · rw [neg_sq, hz]
    · rw [Complex.neg_im]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) him)

private theorem diskQuad_of_halfPhase {w s : ℂ} (hw : ‖w‖ = 1) (hs : ‖s‖ = 1)
    (hsi : 0 < s.im) (hangle : 0 ≤ (w ^ 2 * conj s).im) :
    ∃ w' : ℂ, w' ^ 2 = w ^ 2 ∧ ‖w'‖ = 1 ∧
      ∃ a b c : ℝ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ ≤ 1) ∧
        ((a : ℂ) + (b : ℂ) * w' + (c : ℂ) * w' ^ 2 = s) ∧
        ((a : ℂ) + (b : ℂ) * conj w' + (c : ℂ) * (conj w') ^ 2 = conj s) := by
  have hwa := re_im_sq_eq_one hw
  have hsa := re_im_sq_eq_one hs
  have hsin : w.im ^ 2 - (s.re * w.im - s.im * w.re) ^ 2 =
      s.im * (w ^ 2 * conj s).im := by
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination -(w.im ^ 2) * hsa
  have hsin' : (s.re * w.im - s.im * w.re) ^ 2 ≤ w.im ^ 2 := by
    linarith [mul_nonneg hsi.le hangle]
  have him : w.im ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_sub, neg_sq, mul_pow, zero_pow (by decide : 2 ≠ 0)] at hsin'
    rw [he, zero_pow (by decide : 2 ≠ 0), add_zero] at hwa
    rw [hwa, mul_one] at hsin'
    exact (not_le_of_gt (sq_pos_of_pos hsi)) hsin'
  have hcos : (s.re * w.re + s.im * w.im) ^ 2 +
      (s.re * w.im - s.im * w.re) ^ 2 = 1 := by
    linear_combination (s.re^2 + s.im^2) * hwa + hsa
  have hm : s.re * w.re + s.im * w.im ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_add] at hcos
    have hx : w.re = 0 := by nlinarith [sq_nonneg w.re]
    simp only [hx, mul_zero, zero_add] at he
    exact him ((mul_eq_zero.mp he).resolve_left hsi.ne')
  let w' := if 0 < s.re * w.re + s.im * w.im then w else -w
  have hpow : w' ^ 2 = w ^ 2 := by dsimp [w']; split <;> simp
  have hn : ‖w'‖ = 1 := norm_eq_one_of_sq hpow (by simp [norm_pow, hw])
  have hm' : 0 < s.re * w'.re + s.im * w'.im := by
    dsimp [w']
    split
    · assumption
    · rename_i h
      simp only [Complex.neg_re, Complex.neg_im]
      linarith [lt_of_le_of_ne (le_of_not_gt h) hm]
  have hy' : w'.im ≠ 0 := by dsimp [w']; split <;> simp [him]
  have hd' : |s.re * w'.im - s.im * w'.re| ≤ |w'.im| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    dsimp [w']
    split
    · exact hsin'
    · simp only [Complex.neg_re, Complex.neg_im, neg_sq]
      calc
        (_ : ℝ) = (s.re * w.im - s.im * w.re) ^ 2 := by ring
        _ ≤ _ := hsin'
  obtain ⟨a, b, c, hbnd, hh⟩ :=
    exists_diskQuadratic_interpolation w'.re w'.im s.re s.im hy' (re_im_sq_eq_one hn)
      hsa hm' hd'
  refine ⟨w', hpow, hn, a, b, c, hbnd, ?_, ?_⟩
  · simpa using hh 1 (by norm_num)
  · have hwNeg : (⟨w'.re, (-1 : ℝ) * w'.im⟩ : ℂ) = conj w' := by
      apply Complex.ext <;> simp
    have hsNeg : (⟨s.re, (-1 : ℝ)*s.im⟩ : ℂ) = conj s := by
      apply Complex.ext <;> simp
    simpa only [hwNeg,hsNeg] using hh (-1) (by norm_num)

/-- The half-output-phase test expressed only with multiplication and
conjugation on the unit circle. It avoids branch cuts in phase extraction. -/
theorem exists_diskQuadratic_of_phase_test {x₀ x₁ y₀ y₁ s : ℂ}
    (hx₀ : ‖x₀‖ = 1) (hx₁ : ‖x₁‖ = 1) (hy₀ : ‖y₀‖ = 1)
    (hs : ‖s‖ = 1) (hsi : 0 < s.im) (hsq : s ^ 2 = y₁ * conj y₀)
    (hangle : 0 ≤ (x₁ * conj x₀ * conj s).im) :
    ∃ a b c : ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖a + b * z + c * z ^ 2‖ ≤ 1) ∧
      a + b * x₀ + c * x₀ ^ 2 = y₀ ∧ a + b * x₁ + c * x₁ ^ 2 = y₁ := by
  obtain ⟨w, hw⟩ := exists_unit_sq (x₁ * conj x₀)
  have hwn : ‖w‖ = 1 := norm_eq_one_of_sq hw (by simp [norm_mul, hx₀, hx₁])
  rw [← hw] at hangle
  obtain ⟨w, hw', hwn, a, b, c, hbound, hp, hm⟩ :=
    diskQuad_of_halfPhase hwn hs hsi hangle
  rw [hw] at hw'
  let X := x₀ * w
  let Y := y₀ * s
  have hX : ‖X‖ = 1 := by simp [X, norm_mul, hx₀, hwn]
  have hY : ‖Y‖ = 1 := by simp [Y, norm_mul, hy₀, hs]
  have hwc : w * conj w = 1 := mul_conj_eq_one_of_norm_one hwn
  have hx₀' : x₀ * conj X = conj w := by
    dsimp [X]
    rw [map_mul]
    linear_combination conj w * mul_conj_eq_one_of_norm_one hx₀
  have hx₁' : x₁ * conj X = w := by
    dsimp [X]
    rw [map_mul]
    calc
      _ = (x₁ * conj x₀) * conj w := by ring
      _ = (w * conj w) * w := by rw [← hw']; ring
      _ = _ := by rw [hwc, one_mul]
  have hy₀' : Y * conj s = y₀ := by simp [Y, mul_assoc, mul_conj_eq_one_of_norm_one hs]
  have hy₁' : Y * s = y₁ := by
    dsimp [Y]
    calc
      _ = y₀ * s ^ 2 := by ring
      _ = y₁ * (y₀ * conj y₀) := by rw [hsq]; ring
      _ = _ := by rw [mul_conj_eq_one_of_norm_one hy₀, mul_one]
  have hexp (z : ℂ) :
      Y * (a : ℂ) + (Y * (b : ℂ) * conj X) * z + (Y * (c : ℂ) * (conj X)^2) * z^2 =
        Y * ((a : ℂ) + (b : ℂ) * (z * conj X) + (c : ℂ) * (z * conj X)^2) := by ring
  refine ⟨Y * (a : ℂ), Y * (b : ℂ) * conj X, Y * (c : ℂ) * (conj X)^2, ?_, ?_, ?_⟩
  · intro z hz
    rw [hexp, norm_mul, hY, one_mul]
    exact hbound _ (by simp [norm_mul, hz, hX])
  · rw [hexp, hx₀', hm, hy₀']
  · rw [hexp, hx₁', hp, hy₁']

end Tridisk.ContactGeometry
