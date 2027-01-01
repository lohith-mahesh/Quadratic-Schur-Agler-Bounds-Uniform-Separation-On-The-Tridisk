import Tridisk.MixedDegree.BinarySliceWeights
import Tridisk.MixedDegree.PinnedSliceDeficit

/-! An interior failure of the shifted pinned majorant forces small deficit. -/

namespace Tridisk.MixedDegree

open Complex

private theorem real_binary_discriminant (P Q B : ℝ) (hP : 0 ≤ P)
    (h : ∀ t : ℝ, 0 ≤ P*t^2 - B*t + Q) : B^2 ≤ 4*P*Q := by
  by_cases hp : P = 0
  · subst P
    by_cases hb : B = 0
    · simp [hb]
    · have hf := h ((Q+1)/B)
      have he : B*((Q+1)/B) = Q+1 := by field_simp [hb]
      nlinarith only [hf,he]
  · have hn := mul_nonneg (show 0 ≤ 4*P by positivity) (h (B/(2*P)))
    have he : 4*P*(P*(B/(2*P))^2-B*(B/(2*P))+Q) = 4*P*Q-B^2 := by
      field_simp [hp]
      <;> ring
    rw [he] at hn
    linarith

private theorem real_binary_nonneg_at (P Q B t : ℝ) (hQ : 0 < Q)
    (h : B^2 ≤ 4*P*Q) : 0 ≤ P + Q*t^2 - B*t := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*Q by positivity)
  nlinarith only [sq_nonneg (2*Q*t-B),h]

private theorem slice_weights_discriminant (d b : ℂ) (a l : ℝ)
    (h : ∀ u v : ℂ, ‖d*u^2+b*u*v+(a : ℂ)*v^2‖ ≤ (1-l)*‖u‖^2+l*‖v‖^2)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hD : ‖d‖ ≤ 1-l) :
    (b*u*v).re^2 ≤ 4*(1-l-(d*u^2).re)*(l-((a : ℂ)*v^2).re) := by
  apply real_binary_discriminant
  · have hn : ‖d*u^2‖ = ‖d‖ := by rw [norm_mul,norm_pow,hu,one_pow,mul_one]
    linarith only [hn,hD,Complex.re_le_norm (d*u^2)]
  · intro t
    have ht := (Complex.re_le_norm _).trans (h ((t : ℂ)*u) v)
    rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,hv,one_pow,mul_one] at ht
    have he : d*((t : ℂ)*u)^2+b*((t : ℂ)*u)*v+(a : ℂ)*v^2 =
        ((t^2 : ℝ) : ℂ)*(d*u^2)+(t : ℂ)*(b*u*v)+(a : ℂ)*v^2 := by push_cast; ring
    rw [he] at ht
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at ht ⊢
    linarith only [ht]

/-- Failure inside the disk forces an upper bound on any common constant-term deficit. -/
theorem pinnedSliceDeficit_of_norm_failure (d b : ℂ) (a β Δ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 19/100) (hβ : 0 < β) (hβ' : β ≤ 3/125)
    (hΔ : Δ ≤ 1-a-‖d‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+(a : ℂ)*z^2‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hf : 1-a-β+(a+11899/50000+β)*‖z‖^2 < ‖d+b*z+(a : ℂ)*z^2‖) :
    Δ < pinnedSliceDeficit (11899/50000) a β := by
  let g : ℝ := 11899/50000
  have hg : 0 < g := by norm_num [g]
  have haN : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  obtain ⟨l,hal,hdl,hw⟩ := quadraticSlice_exists_weights d b (a : ℂ) 1 zero_le_one h
  rw [haN] at hal
  have hD : ‖d‖ ≤ 1-l := by linarith only [hdl]
  let r := l-a
  have hr : 0 ≤ r := sub_nonneg.mpr hal
  have hwp := hw 1 z
  simp at hwp
  have hrβ : r < β := by
    by_contra! he
    have hs : 0 ≤ 1-‖z‖^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
    have hT : 0 ≤ (r-β) * (1-‖z‖^2) := mul_nonneg (sub_nonneg.mpr he) hs
    dsimp [r] at hT
    have hgZ := mul_nonneg (show 0 ≤ (11899/50000 : ℝ) by norm_num) (sq_nonneg ‖z‖)
    nlinarith only [hf,hwp,hT,hgZ]
  obtain ⟨u,hu,hu'⟩ := exists_square_phase (d+b*z+(a : ℂ)*z^2)
  obtain ⟨v,hv,hzv⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ v*(‖z‖ : ℂ) = u*z := by
    by_cases h0 : z = 0
    · exact ⟨u,hu,by simp [h0]⟩
    · have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have hN : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      refine ⟨u*z/(‖z‖ : ℂ),?_,div_mul_cancel₀ _ hN⟩
      rw [norm_div,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hp.le, div_self hp.ne']
  let X := 1-a-(d*u^2).re
  let Y := a-((a : ℂ)*v^2).re
  let B := (b*u*v).re
  have hvbd : ‖(a : ℂ)*v^2‖ = a := by rw [norm_mul,norm_pow,hv,one_pow,mul_one,haN]
  have hY : 0 ≤ Y := by
    change 0 ≤ a-((a : ℂ)*v^2).re
    linarith only [Complex.re_le_norm ((a : ℂ)*v^2),hvbd]
  have hY' : Y ≤ 2*a := by
    change a-((a : ℂ)*v^2).re ≤ 2*a
    linarith only [(abs_le.mp (Complex.abs_re_le_norm ((a : ℂ)*v^2))).1,hvbd]
  have hubd : ‖d*u^2‖ = ‖d‖ := by rw [norm_mul,norm_pow,hu,one_pow,mul_one]
  have hX : Δ ≤ X := by
    change Δ ≤ 1-a-(d*u^2).re
    linarith only [hΔ,Complex.re_le_norm (d*u^2),hubd]
  have hdisc : B^2 ≤ 4*(X-r)*(Y+r) := by
    have hh := slice_weights_discriminant d b a l hw u v hu hv hD
    convert hh using 1 <;> dsimp [B,X,Y,r] <;> ring
  have hval : ‖d+b*z+(a : ℂ)*z^2‖ =
      (d*u^2).re+B*‖z‖+((a : ℂ)*v^2).re*‖z‖^2 := by
    rw [← hu']
    have he : u^2*(d+b*z+(a : ℂ)*z^2) =
        d*u^2+(b*u*v)*(‖z‖ : ℂ)+((a : ℂ)*v^2)*((‖z‖^2 : ℝ) : ℂ) := by
      push_cast
      calc
        _ = d*u^2 + b*u*(u*z) + (a : ℂ)*(u*z)^2 := by ring
        _ = _ := by rw [← hzv]; ring
    rw [he]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,B]
  have hfailed : X-β+(Y+g+β)*‖z‖^2-B*‖z‖ < 0 := by
    rw [hval] at hf
    change 1-a-(d*u^2).re-β+(a-((a : ℂ)*v^2).re+11899/50000+β)*‖z‖^2-B*‖z‖ < 0
    linarith only [hf]
  have hfdisc : 4*(X-β)*(Y+g+β) < B^2 := by
    by_contra hn
    have hp : 0 < Y+g+β := by positivity
    exact (not_lt_of_ge (real_binary_nonneg_at _ _ _ _ hp (le_of_not_gt hn))) hfailed
  have hBn : ‖b*u*v‖ = ‖b‖ := by rw [norm_mul,norm_mul,hu,hv,mul_one,mul_one]
  have hBn' : B^2 ≤ ‖b‖^2 := by
    rw [← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2
    rw [← hBn]
    exact Complex.abs_re_le_norm _
  obtain ⟨k,hk,hk'⟩ := exists_square_phase b
  have hk2 : ‖k^2‖ = 1 := by rw [norm_pow,hk,one_pow]
  have hbdisc := slice_weights_discriminant d b a l hw (k^2) 1 hk2 norm_one hD
  rw [mul_one,mul_comm b,hk'] at hbdisc
  have hbdisc' : ‖b‖^2 ≤ 4*(1-l-(d*(k^2)^2).re)*r := by
    simpa only [one_pow,mul_one,Complex.ofReal_re,r] using hbdisc
  have hkd : ‖d*(k^2)^2‖ = ‖d‖ := by rw [norm_mul,norm_pow,hk2,one_pow,mul_one]
  have hD' : 1-l-(d*(k^2)^2).re ≤ 2*(1-a) := by
    linarith only [hkd,(abs_le.mp (Complex.abs_re_le_norm (d*(k^2)^2))).1,hD,hal]
  have hbcap : ‖b‖^2 ≤ 8*(1-a)*r := by
    nlinarith only [hbdisc', mul_le_mul_of_nonneg_right hD' hr]
  apply pinnedSliceDeficit_of_interior_failure g a β X Y r Δ
    ha ha' hβ hβ' (by norm_num [g]) (by norm_num [g]) hX hY hY' hr hrβ
  intro hBX
  constructor
  · have hd := hfdisc.trans_le hdisc
    nlinarith only [hd,mul_nonneg (sub_nonneg.mpr hrβ.le) (sub_nonneg.mpr hBX.le)]
  · nlinarith only [hfdisc, hBn', hbcap]

end Tridisk.MixedDegree
