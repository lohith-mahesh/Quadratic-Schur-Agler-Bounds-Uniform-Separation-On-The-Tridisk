import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Scalar norm estimates for the matrix products and paired shifts in Ray's construction. -/

namespace Tridisk.Ray

lemma triangular_real_bound {a b c x y : ℝ}
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2)) :
    (a * x) ^ 2 + (c * x + b * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  have hD : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) - c ^ 2 := sub_nonneg.mpr hc
  have heq :
      (1 - b ^ 2) * (x ^ 2 + y ^ 2 - ((a * x) ^ 2 + (c * x + b * y) ^ 2)) =
        ((1 - b ^ 2) * y - b * c * x) ^ 2 +
        ((1 - a ^ 2) * (1 - b ^ 2) - c ^ 2) * x ^ 2 := by ring
  have hpos : 0 < 1 - b ^ 2 := sub_pos.mpr hb
  have hnn : 0 ≤ (1 - b ^ 2) *
      (x ^ 2 + y ^ 2 - ((a * x) ^ 2 + (c * x + b * y) ^ 2)) := by
    rw [heq]
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hpos)

lemma triangular_complex_bound {a b c : ℝ} (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2)) (x y : ℂ) :
    ‖(a : ℂ) * x‖ ^ 2 + ‖(c : ℂ) * x + (b : ℂ) * y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := norm_add_le ((c : ℂ) * x) ((b : ℂ) * y)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀,
    abs_of_nonneg hb₀] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (add_le_add_left hs _).trans (triangular_real_bound hb hc)

noncomputable def matrixRow (r σ : ℝ) (u : ℂ × ℂ) (f : ℂ) : ℂ × ℂ :=
  ((r : ℂ) * u.1 - (σ : ℂ) * star f * u.2, (σ : ℂ) * f * u.1 + (r : ℂ) * u.2)

lemma matrixRow_energy (r σ : ℝ) (u : ℂ × ℂ) (f : ℂ) :
    Complex.normSq (matrixRow r σ u f).1 + Complex.normSq (matrixRow r σ u f).2 =
      (r ^ 2 + σ ^ 2 * Complex.normSq f) * (Complex.normSq u.1 + Complex.normSq u.2) := by
  simp only [matrixRow, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma matrixRow_contractive {r σ : ℝ} (hr : r ^ 2 + σ ^ 2 ≤ 1)
    {u : ℂ × ℂ} (hu : Complex.normSq u.1 + Complex.normSq u.2 ≤ 1)
    {f : ℂ} (hf : Complex.normSq f ≤ 1) :
    Complex.normSq (matrixRow r σ u f).1 + Complex.normSq (matrixRow r σ u f).2 ≤ 1 := by
  rw [matrixRow_energy]
  have h1 : r ^ 2 + σ ^ 2 * Complex.normSq f ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg σ)]
  have h0 : 0 ≤ Complex.normSq u.1 + Complex.normSq u.2 :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact mul_le_one₀ h1 h0 hu

theorem matrixProduct_entry_norm {r σ : ℝ} (hr : r ^ 2 + σ ^ 2 ≤ 1)
    (fs : List ℂ) (hf : ∀ f ∈ fs, ‖f‖ ≤ 1) :
    ‖(fs.foldl (matrixRow r σ) (1,0)).2‖ ≤ 1 := by
  have hen (u : ℂ × ℂ) (hu : Complex.normSq u.1 + Complex.normSq u.2 ≤ 1) :
      Complex.normSq (fs.foldl (matrixRow r σ) u).1 +
        Complex.normSq (fs.foldl (matrixRow r σ) u).2 ≤ 1 := by
    induction fs generalizing u with
    | nil => exact hu
    | cons f fs ih =>
        have hf₀ : Complex.normSq f ≤ 1 := by
          rw [← Complex.sq_norm]
          nlinarith [hf f (by simp), norm_nonneg f]
        exact ih (fun g hg => hf g (by simp [hg])) _ (matrixRow_contractive hr hu hf₀)
  have h := hen (1,0) (by simp)
  have h₁ := Complex.normSq_nonneg ((fs.foldl (matrixRow r σ) (1,0)).1)
  simp only [← Complex.sq_norm] at h
  nlinarith [norm_nonneg ((fs.foldl (matrixRow r σ) (1,0)).2)]

end Tridisk.Ray

