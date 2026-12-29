import Tridisk.Certificates.TriangleDerivativeIdentification

/-! The two scalar probes used away from the balanced plane. Multiplication
by the conjugate of the squared third coordinate cancels the nuisance
coefficient before taking the difference of the imaginary parts. -/

namespace Tridisk

open ComplexConjugate
open Certificates.TriangleDerivativeChecks

private noncomputable def probeEll : ℝ := Real.sqrt (2 * probeK - probeK ^ 2)
noncomputable def probeDelta : ℂ := ⟨-probeK, probeEll⟩

private theorem k_bounds : 0 < probeK ∧ probeK < 1 := by
  unfold probeK
  constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]

private theorem ell_sq : probeEll ^ 2 = 2 * probeK - probeK ^ 2 := by
  apply Real.sq_sqrt
  rw [show 2 * probeK - probeK ^ 2 = probeK * (2 - probeK) by ring]
  exact mul_nonneg k_bounds.1.le (by linarith [k_bounds.2])

private theorem delta_norm_sq : ‖probeDelta‖ ^ 2 = 2 * probeK := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change -probeK * -probeK + probeEll * probeEll = _
  nlinarith only [ell_sq]

/-- The selected perturbation and its conjugate are scalar phases. -/
theorem triangle_probePhase_norm : ‖1 + probeDelta‖ = 1 := by
  have h : ‖1 + probeDelta‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (1 - probeK) * (1 - probeK) + (0 + probeEll) * (0 + probeEll) = _
    nlinarith only [ell_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

private theorem third_norm_sq (h a : ℝ) :
    ‖-(h : ℂ) + (a : ℂ) * probeDelta‖ ^ 2 =
      h ^ 2 + 2 * h * a * probeK + 2 * a ^ 2 * probeK := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [probeDelta, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re,
    Complex.im, zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
  linear_combination a ^ 2 * ell_sq

private theorem lead_product_re (h a u : ℝ) :
    ((1 + (u : ℂ) * probeDelta) * conj (-(h : ℂ) + (a : ℂ) * probeDelta)).re =
      -(h + a * probeK - u * probeK * (h + 2 * a)) := by
  simp only [probeDelta, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re,
    Complex.im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
  linear_combination (u * a) * ell_sq

private theorem lead_product_im (h a u : ℝ) :
    ((1 + (u : ℂ) * probeDelta) * conj (-(h : ℂ) + (a : ℂ) * probeDelta)).im =
      -probeEll * (a + u * h) := by
  simp only [probeDelta, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re,
    Complex.im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
  ring

/-- Scalar normal form at the real-leading point of a distinguished-side
path. If the two probe values are bounded by S, their signed difference
gives the exact lower bound F. -/
theorem triangle_twoProbe_lower {h a d S : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (ha : 0 ≤ a) (ξ b : ℂ)
    (hξ : ‖ξ‖ ^ 2 = d - a ^ 2 - (d + a * h) ^ 2 / (1 - h ^ 2))
    (hprobe : ∀ δ ∈ ({probeDelta, conj probeDelta} : Set ℂ),
      ‖((1 - h ^ 2 : ℝ) : ℂ) * (1 + (((d + a * h) / (1 - h ^ 2) : ℝ) : ℂ) * δ) ^ 2 +
        ξ ^ 2 * δ ^ 2 + b * (-(h : ℂ) + (a : ℂ) * δ) ^ 2‖ ≤ S) :
    probeF h a d ≤ S := by
  let R := 1 - h ^ 2
  let u := (d + a * h) / R
  let A (δ : ℂ) := 1 + (u : ℂ) * δ
  let B (δ : ℂ) := -(h : ℂ) + (a : ℂ) * δ
  let Q (δ : ℂ) := (R : ℂ) * A δ ^ 2 + ξ ^ 2 * δ ^ 2 + b * B δ ^ 2
  let M := h ^ 2 + 2 * h * a * probeK + 2 * a ^ 2 * probeK
  have hR : 0 < R := by dsimp [R]; nlinarith [mul_pos (sub_pos.mpr hh1) (show 0 < 1+h by linarith)]
  have hM : 0 < M := by
    have hk := k_bounds.1
    dsimp [M]
    positivity
  have hB (δ : ℂ) (hδ : δ ∈ ({probeDelta, conj probeDelta} : Set ℂ)) : ‖B δ‖ ^ 2 = M := by
    rcases Set.mem_insert_iff.mp hδ with rfl | hz
    · exact third_norm_sq h a
    · have hδ' := Set.mem_singleton_iff.mp hz
      subst δ
      have he : B (conj probeDelta) = conj (B probeDelta) := by simp [B]
      rw [he, Complex.norm_conj]
      exact third_norm_sq h a
  have hδn (δ : ℂ) (hδ : δ ∈ ({probeDelta, conj probeDelta} : Set ℂ)) :
      ‖δ‖ ^ 2 = 2 * probeK := by
    rcases Set.mem_insert_iff.mp hδ with rfl | hz
    · exact delta_norm_sq
    · have hδ' := Set.mem_singleton_iff.mp hz
      subst δ
      rw [Complex.norm_conj]
      exact delta_norm_sq
  let cut (δ : ℂ) := Q δ * (conj (B δ)) ^ 2
  let err (δ : ℂ) := ξ ^ 2 * δ ^ 2 * (conj (B δ)) ^ 2
  let z := A probeDelta * conj (B probeDelta)
  have hcA : A (conj probeDelta) = conj (A probeDelta) := by simp [A]
  have hcB : B (conj probeDelta) = conj (B probeDelta) := by simp [B]
  have expand (δ : ℂ) (hδ : δ ∈ ({probeDelta, conj probeDelta} : Set ℂ)) :
      cut δ = (R : ℂ) * (A δ * conj (B δ)) ^ 2 + err δ + b * ((M ^ 2 : ℝ) : ℂ) := by
    have hm : B δ * conj (B δ) = (M : ℂ) := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hB δ hδ]
    change ((R : ℂ) * A δ ^ 2 + ξ ^ 2 * δ ^ 2 + b * B δ ^ 2) * (conj (B δ)) ^ 2 = _
    rw [Complex.ofReal_pow, ← hm]
    dsimp [err]
    ring
  have herr (δ : ℂ) (hδ : δ ∈ ({probeDelta, conj probeDelta} : Set ℂ)) :
      ‖err δ‖ = ‖ξ‖ ^ 2 * (2 * probeK) * M := by
    simp only [err, norm_mul, norm_pow, Complex.norm_conj, hB δ hδ, hδn δ hδ]
  have hcut (δ : ℂ) (hδ : δ ∈ ({probeDelta, conj probeDelta} : Set ℂ)) :
      ‖cut δ‖ ≤ S * M := by
    simp only [cut, norm_mul, norm_pow, Complex.norm_conj, hB δ hδ]
    exact mul_le_mul_of_nonneg_right (hprobe δ hδ) hM.le
  let p := probeDelta
  let q := conj probeDelta
  have hp : p ∈ ({probeDelta, conj probeDelta} : Set ℂ) := Set.mem_insert _ _
  have hq : q ∈ ({probeDelta, conj probeDelta} : Set ℂ) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have he : cut p - cut q = (R : ℂ) * (z^2 - conj (z^2)) + (err p - err q) := by
    rw [expand p hp, expand q hq]
    change (R : ℂ) * z ^ 2 + err p + _ -
      ((R : ℂ) * (A (conj probeDelta) * conj (B (conj probeDelta))) ^ 2 + err q + _) = _
    rw [hcA, hcB, ← map_mul, ← map_pow]
    ring
  have hdiff : (cut p - cut q).im ≤ 2 * (S * M) := by
    have hm := (Complex.im_le_norm (cut p - cut q)).trans
      ((norm_sub_le _ _).trans (add_le_add (hcut p hp) (hcut q hq)))
    linarith
  have herrdiff : -(2 * (‖ξ‖ ^ 2 * (2 * probeK) * M)) ≤ (err p - err q).im := by
    have hp' := (abs_le.mp (Complex.abs_im_le_norm (err p))).1
    have hq' := Complex.im_le_norm (err q)
    rw [herr p hp] at hp'
    rw [herr q hq] at hq'
    rw [Complex.sub_im]
    linarith
  rw [he, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.sub_im, Complex.conj_im] at hdiff
  have hzRe : z.re = -(h + a * probeK - u * probeK * (h + 2 * a)) := lead_product_re h a u
  have hzIm : z.im = -probeEll * (a + u * h) := lead_product_im h a u
  have hzsq : (z ^ 2).im =
      2 * probeEll * (a + u * h) * (h + a * probeK - u * probeK * (h + 2 * a)) := by
    rw [pow_two, Complex.mul_im, hzRe, hzIm]
    ring
  have hpair : R * (a + u * h) = a + h * d := by
    dsimp only [u]
    field_simp [hR.ne']
    dsimp [R]
    ring
  have hm : R * (z ^ 2).im ≤ M * (S + 2 * probeK * ‖ξ‖ ^ 2) := by
    nlinarith only [hdiff, herrdiff]
  have hm' : R * (z ^ 2).im / M ≤ S + 2 * probeK * ‖ξ‖ ^ 2 := (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hm)
  rw [hzsq, show R * (2 * probeEll * (a + u * h) * (h + a * probeK - u * probeK * (h + 2*a))) =
    2 * probeEll * (R * (a + u*h)) * (h + a * probeK - u * probeK * (h + 2*a)) by ring, hpair, hξ] at hm'
  change 2 * probeEll * (a + h*d) * (h + a * probeK - u * probeK * (h + 2*a)) / M -
    2 * probeK * (d - a ^ 2 - (d + a*h)^2 / (1 - h^2)) ≤ S
  linarith

end Tridisk
