import Tridisk.Homogeneous.TorusDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! From the torus discriminant to a real quadratic upper bound. -/

namespace Tridisk

open ComplexConjugate

/-- The symmetric polynomial after normalizing the product of the coordinates. -/
def symmetricValue (a : ℝ) (s : ℂ) : ℂ := (a : ℂ) * s ^ 2 - 2 * ((a : ℂ) + 1) * conj s

theorem symmetricValue_normSq (a : ℝ) (s : ℂ) :
    Complex.normSq (symmetricValue a s) =
      a ^ 2 * (Complex.normSq s) ^ 2 + 4 * (a + 1) ^ 2 * Complex.normSq s
        - 4 * a * (a + 1) * (s ^ 3).re := by
  simp only [symmetricValue, Complex.normSq_apply, pow_succ, pow_zero, mul_one,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

theorem symmetricValue_normSq_le {a : ℝ} (ha : 0 ≤ a) {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    let u := Complex.normSq (x + y + z)
    Complex.normSq (symmetricValue a (x + y + z)) ≤
      -(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u + 27 * a * (a + 1) / 2 := by
  dsimp
  let s := x + y + z
  change Complex.normSq (symmetricValue a s) ≤ _
  have hd := torus_discriminant_nonpos hx hy hz hp
  dsimp at hd
  change (‖s‖ ^ 2) ^ 2 + 18 * ‖s‖ ^ 2 - 27 - 8 * (s ^ 3).re ≤ 0 at hd
  rw [Complex.sq_norm] at hd
  have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a * (a + 1) / 2 by positivity) hd
  rw [symmetricValue_normSq]
  linarith only [ht]

theorem symmetricValue_one_normSq_le {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    Complex.normSq (symmetricValue 1 (x + y + z)) ≤ 25 := by
  let s := x + y + z
  change Complex.normSq (symmetricValue 1 s) ≤ 25
  by_cases ht : 1 ≤ ‖s‖
  · have h := symmetricValue_normSq_le (show (0 : ℝ) ≤ 1 by norm_num) hx hy hz hp
    dsimp at h
    change Complex.normSq (symmetricValue 1 s) ≤ _ at h
    norm_num at h
    have hu : 1 ≤ Complex.normSq s := by
      rw [← Complex.sq_norm]
      nlinarith only [ht, sq_nonneg (‖s‖ - 1)]
    linarith only [h, hu]
  · have hs : ‖s‖ ≤ 1 := le_of_not_ge ht
    have hw : symmetricValue 1 s = s ^ 2 - 4 * conj s := by
      unfold symmetricValue
      push_cast
      ring
    have h : ‖symmetricValue 1 s‖ ≤ 5 := by
      rw [hw]
      calc
        _ ≤ ‖s ^ 2‖ + ‖(4 : ℂ) * conj s‖ := norm_sub_le _ _
        _ = ‖s‖ ^ 2 + 4 * ‖s‖ := by norm_num [norm_mul, norm_pow]
        _ ≤ 5 := by linarith only [hs, pow_le_one₀ (norm_nonneg s) hs (n := 2)]
    rw [← Complex.sq_norm]
    nlinarith only [h, norm_nonneg (symmetricValue 1 s)]

/-- The symmetric quadratic before applying any common coordinate phase. -/
def symmetricQuadratic (a b x y z : ℂ) : ℂ :=
  a * (x ^ 2 + y ^ 2 + z ^ 2) + 2 * b * (x * y + x * z + y * z)

theorem symmetricQuadratic_of_product_one (a : ℝ) {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    symmetricQuadratic (a : ℂ) (-1) x y z = symmetricValue a (x + y + z) := by
  rw [symmetricValue, conj_sum_eq_pair_sum hx hy hz hp]
  unfold symmetricQuadratic
  ring

theorem symmetricQuadratic_rotation (a b r x y z : ℂ) :
    symmetricQuadratic a b (r * x) (r * y) (r * z) =
      r ^ 2 * symmetricQuadratic a b x y z := by
  unfold symmetricQuadratic
  ring

/-- A common unit phase makes the product of the coordinates one. -/
theorem exists_normalizing_rotation {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (r * x) * (r * y) * (r * z) = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (x * y * z)⁻¹ (by decide : 0 < (3 : ℕ))
  have hnr : ‖r‖ = 1 := by
    have h := congrArg norm hr
    simp [norm_pow, norm_inv, norm_mul, hx, hy, hz] at h
    have hr0 := norm_nonneg r
    have hf : (‖r‖ - 1) * (‖r‖ ^ 2 + ‖r‖ + 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt (by positivity)))
  have hprod : (r * x) * (r * y) * (r * z) = 1 := by
    have h0 : x * y * z ≠ 0 := by
      intro hh
      have h := congrArg norm hh
      simp [norm_mul, hx, hy, hz] at h
    calc
      _ = r ^ 3 * (x * y * z) := by ring
      _ = 1 := by rw [hr, inv_mul_cancel₀ h0]
  exact ⟨r, hnr, hprod⟩

theorem symmetricQuadratic_kv_norm_le {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖symmetricQuadratic 1 (-1) x y z‖ ≤ 5 := by
  obtain ⟨r, hnr, hprod⟩ := exists_normalizing_rotation hx hy hz
  have h :=
    symmetricValue_one_normSq_le (by simp [norm_mul, hnr, hx] : ‖r * x‖ = 1)
      (by simp [norm_mul, hnr, hy] : ‖r * y‖ = 1)
      (by simp [norm_mul, hnr, hz] : ‖r * z‖ = 1) hprod
  rw [← symmetricQuadratic_of_product_one 1 (by simp [norm_mul, hnr, hx])
      (by simp [norm_mul, hnr, hy]) (by simp [norm_mul, hnr, hz]) hprod] at h
  rw [Complex.ofReal_one, symmetricQuadratic_rotation, ← Complex.sq_norm, norm_mul, norm_pow,
    hnr] at h
  norm_num at h
  nlinarith [norm_nonneg (symmetricQuadratic 1 (-1) x y z)]

theorem symmetricQuadratic_kv_attains :
    ‖symmetricQuadratic 1 (-1) 1 1 (-1)‖ = 5 := by
  rw [show symmetricQuadratic 1 (-1) 1 1 (-1) = (5 : ℂ) by norm_num [symmetricQuadratic]]
  norm_num

end Tridisk
