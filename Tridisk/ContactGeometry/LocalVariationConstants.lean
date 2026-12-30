import Tridisk.Foundations.Constants
import Tridisk.ContactGeometry.LocalContactAlgebra
import Tridisk.ContactGeometry.LocalScalars
import Mathlib.Analysis.Complex.Basic

/-! Exact slack in the scalar second variation after correcting the
constant-direction loss in the real Gram calculation. -/

namespace Tridisk.ContactGeometry

noncomputable def contactChi (r : ℝ) : ℝ := -(29+17*r)/(25*r-86)

theorem contactChi_bounds : (-23 : ℝ) ≤ contactChi (Real.sqrt 13) ∧
    contactChi (Real.sqrt 13) ≤ -20 := by
  obtain ⟨h₁,h₂⟩ := sqrtThirteen_bounds
  have hd : 0 < 25*Real.sqrt 13-86 := by linarith
  unfold contactChi
  constructor
  · apply (le_div_iff₀ hd).2
    linarith
  · apply (div_le_iff₀ hd).2
    linarith

theorem exact_contact_variation_coefficients (b : ℝ)
    (hb : b^2 = (7*Real.sqrt 13-23)/8) :
    let w := exceptionalPoint (Real.sqrt 13) b
    gamma^2 * (Complex.normSq (w+2))^2 ≥ 3 ∧
      gamma^2 * Complex.normSq
        ((contactChi (Real.sqrt 13) : ℂ)*(w^2-1)+2*(1-w))/3 ≥ 100 := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let w := exceptionalPoint r b
  change gamma^2 * (Complex.normSq (w+2))^2 ≥ 3 ∧
    gamma^2 * Complex.normSq ((χ : ℂ)*(w^2-1)+2*(1-w))/3 ≥ 100
  have hr : r^2 = 13 := Real.sq_sqrt (by norm_num)
  have hg : (3/2 : ℝ) ≤ gamma^2 := by
    rw [gamma_sq]
    obtain ⟨hl, _⟩ := sqrtThirteen_bounds
    linarith
  obtain ⟨hreal, hub⟩ := sqrtThirteen_bounds
  have hl : (18/5 : ℝ) ≤ r := by change _ ≤ Real.sqrt 13; linarith
  have hh : r ≤ 5 := by change Real.sqrt 13 ≤ _; linarith
  have hb' : b^2 = (7*r-23)/8 := hb
  have h₁ : Complex.normSq (w+2) = r-2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₂ : Complex.normSq (w-1) = (11-r)/2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₃ : Complex.normSq ((χ : ℂ)*(w+1)-2) = (r-3)/2*χ^2 - (r-3)*χ + 4 := by
    simp [w, exceptionalPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination χ^2*hb' + (χ^2/16)*hr
  have hmul : (χ : ℂ)*(w^2-1)+2*(1-w) = (w-1)*((χ : ℂ)*(w+1)-2) := by ring
  have h₁' : (64/25 : ℝ) ≤ (r-2)^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 8/5) (by linarith : 0 ≤ r-2)).2
      (by linarith : (8/5 : ℝ) ≤ r-2)
    norm_num at h
    exact h
  have h₂' : (3 : ℝ) ≤ (11-r)/2 := by linarith
  have hχ : χ ≤ -20 := contactChi_bounds.2
  have hχ2 : (400 : ℝ) ≤ χ^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 20) (by linarith : 0 ≤ -χ)).2
      (by linarith : (20 : ℝ) ≤ -χ)
    nlinarith only [h]
  have h₃' : (100 : ℝ) ≤ (r-3)/2*χ^2 - (r-3)*χ + 4 := by
    have h := mul_le_mul (show (3/10 : ℝ) ≤ (r-3)/2 by linarith) hχ2
      (by norm_num : (0 : ℝ) ≤ 400) (show 0 ≤ (r-3)/2 by linarith)
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r-3 by linarith) (show χ ≤ 0 by linarith)
    nlinarith only [h, hn]
  constructor
  · rw [h₁]
    have h := mul_le_mul hg h₁' (by norm_num : (0 : ℝ) ≤ 64/25) (sq_nonneg gamma)
    linarith only [h]
  · rw [hmul, Complex.normSq_mul, h₂, h₃]
    have h : (300 : ℝ) ≤ ((11-r)/2)*((r-3)/2*χ^2 - (r-3)*χ + 4) := by
      have h := mul_le_mul h₂' h₃' (by norm_num : (0 : ℝ) ≤ 100) (by linarith : 0 ≤ (11-r)/2)
      norm_num at h
      exact h
    have h' := mul_le_mul hg h (by norm_num : (0 : ℝ) ≤ 300) (sq_nonneg gamma)
    linarith only [h']

theorem corrected_variation_gap {ε k v m a b : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^15) (hk : ε/2 < k)
    (hv : 0 ≤ v) (hm : 0 ≤ m) (ha : 3 ≤ a) (hb : 100 ≤ b)
    (hdecomp : k^2 ≤ 15*m+533*v) :
    (3/125 : ℝ)*ε^2 < a*m+(b-33)*v-1440000000*ε^3 := by
  have h := local_variation_gap (b := b-13) hε hsmall hk hv hm ha (by linarith) hdecomp
  linarith only [h]

end Tridisk.ContactGeometry
