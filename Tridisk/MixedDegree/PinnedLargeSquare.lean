import Tridisk.MixedDegree.PinnedSliceRadial
import Tridisk.MixedDegree.BinarySliceWeights
import Tridisk.MixedDegree.PinnedSliceEnvelope
import Tridisk.MixedDegree.MissingMixedCoefficient

/-! A uniform pinned-slice bound when the distinguished square coefficient
is at least nineteen hundredths of the scalar norm. -/

namespace Tridisk.MixedDegree

open Complex
open scoped ENNReal

private theorem pinnedSliceRadialGain_le_of_largeSquare (a : ℝ) (b d : ℂ)
    (ha : 19/100 ≤ a) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + b*z + d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ 11899/50000 := by
  have ha0 : 0 ≤ a := by linarith
  have hB := norm_linearCoefficient_le_one_of_torus (a : ℂ) b d hpp
  have h0 := (pinnedSliceRadialGain_le a s b d ha0 hs hs' hpp).trans
    (mul_le_of_le_one_right (mul_nonneg hs (sub_nonneg.mpr hs')) hB)
  by_cases hsmall : s < 7/20
  · have hh := mul_nonneg (show 0 ≤ 7/20-s by linarith) (show 0 ≤ 13/20-s by linarith)
    linarith only [h0,show s*(1-s) ≤ (91/400 : ℝ) by nlinarith only [hh]]
  by_cases hlarge : 13/20 < s
  · have hh := mul_nonneg (show 0 ≤ s-7/20 by linarith) (show 0 ≤ s-13/20 by linarith)
    linarith only [h0,show s*(1-s) ≤ (91/400 : ℝ) by nlinarith only [hh]]
  have hm0 : (7/20 : ℝ) ≤ s := le_of_not_gt hsmall
  have hm1 : s ≤ (13/20 : ℝ) := le_of_not_gt hlarge
  have hh := pinnedSliceRadialGain_le_interpolation a s (1/4) b d ha0 hs (by linarith)
    (by norm_num) (by norm_num) hpp
  norm_num at hh
  have hden : 0 < 1+s/4 := by linarith
  have hlo : (11/100 : ℝ) ≤ (a*(1+s)/2)/(1+s/4) := by
    apply (le_div_iff₀ hden).2
    have hx := mul_le_mul ha (show 27/20 ≤ 1+s by linarith) (by linarith) ha0
    linarith only [hx,hm1]
  have hls : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by positivity)]
  have hsqrt : 1 ≤ Real.sqrt (1+(1/15)*(1-s^2)) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hls]
  have hup : (1+s)*(1/15)/(1+Real.sqrt (1+(1/15)*(1-s^2))) ≤ (11/200 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < 1+Real.sqrt (1+(1/15)*(1-s^2)))).2
    linarith only [hsqrt,hm1]
  have hquarter : s*(1-s) ≤ (1/4 : ℝ) := by
    nlinarith only [sq_nonneg (s-1/2)]
  have hfac : 1 - 2 * (1 / 4 : ℝ) * a * (1+s)/(1+(1/4)*s)
      + (1+s)*(1/15)/(1+Real.sqrt (1+(1/15)*(1-s^2))) ≤ 189 / 200 := by
    have he : 2 * (1/4 : ℝ)*a*(1+s)/(1+(1/4)*s) = (a*(1+s)/2)/(1+s/4) := by ring
    rw [he]
    linarith only [hlo,hup]
  have hcap := (mul_le_mul_of_nonneg_left hfac (mul_nonneg hs (sub_nonneg.mpr hs'))).trans
    (mul_le_mul_of_nonneg_right hquarter (by norm_num))
  apply (le_trans _ hcap).trans (by norm_num)
  simpa only [show ((1/4 : ℝ)^2/(1-(1/4)^2)) = 1/15 by norm_num, mul_assoc,
    show (2 * (1/4 : ℝ)) = 1/2 by norm_num] using hh

/-- Any normalized slice with a sufficiently large real nonnegative square
coefficient has a majorant of cost (61899/50000). -/
theorem quadraticSlice_envelope_of_largeSquare (d b : ℂ) (a : ℝ) (ha : 19/100 ≤ a)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+(a : ℂ)*z^2‖ ≤ 1) :
    0 ≤ 1-a ∧ ∀ z : ℂ, ‖d+b*z+(a : ℂ)*z^2‖ ≤
      (1-a)+(a+11899/50000)*‖z‖^2 := by
  have ha0 : 0 ≤ a := by linarith
  have haNorm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hA := (quadraticSlice_interior_of_torus_norm d b (a : ℂ) 1 zero_le_one h 0 (by simp)).1
  rw [haNorm] at hA
  refine ⟨by linarith, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · have hi := (quadraticSlice_interior_of_torus_norm d b (a : ℂ) 1 zero_le_one h z hz).2
    rw [haNorm] at hi
    exact hi.trans (by nlinarith only [sq_nonneg ‖z‖])
  · have hz' : 0 < ‖z‖ := by linarith [le_of_not_ge hz]
    have hzne : z ≠ 0 := norm_pos_iff.mp hz'
    let u := z⁻¹
    let s := ‖u‖
    have hs : 0 < s := norm_pos_iff.mpr (inv_ne_zero hzne)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hs' : s ≤ 1 := by
      change ‖z⁻¹‖ ≤ 1
      rw [norm_inv, inv_le_one₀ hz']
      exact (le_of_not_ge hz)
    let t := u/(s : ℂ)
    have ht : ‖t‖ = 1 := by
      rw [show t = _ by rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.le, div_self hs.ne']
    have hts : t*(s : ℂ) = u := by dsimp [t]; exact div_mul_cancel₀ _ hsc
    have hrev (v : ℂ) (hv : ‖v‖ = 1) : ‖(a : ℂ)+(b*t)*v+(d*t^2)*v^2‖ ≤ 1 := by
      let w := t*v
      have hw : ‖w‖ = 1 := by dsimp [w]; rw [norm_mul,ht,hv,mul_one]
      have hwn : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
      have hr := h w⁻¹ (by rw [norm_inv,hw,inv_one])
      have he : (a : ℂ)+(b*t)*v+(d*t^2)*v^2 =
          w^2*(d+b*w⁻¹+(a : ℂ)*(w⁻¹)^2) := by
        rw [show (a : ℂ)+(b*t)*v+(d*t^2)*v^2 = (a : ℂ)+b*w+d*w^2 by dsimp [w]; ring]
        field_simp [hwn]
        <;> ring
      rwa [he,norm_mul,norm_pow,hw,one_pow,one_mul]
    have hr := pinnedSliceRadialGain_le_of_largeSquare a (b*t) (d*t^2) ha s hs.le hs' hrev
    unfold pinnedSliceRadialGain at hr
    rw [show (a : ℂ)+b*t*(s : ℂ)+d*t^2*(s : ℂ)^2 =
      (a : ℂ)+b*u+d*u^2 by rw [← hts]; ring] at hr
    have he : d+b*z+(a : ℂ)*z^2 = z^2*((a : ℂ)+b*u+d*u^2) := by
      dsimp [u]
      field_simp [hzne]
      <;> ring
    rw [he,norm_mul,norm_pow]
    have hprod : ‖z‖^2 * s^2 = 1 := by
      change ‖z‖^2 * ‖z⁻¹‖^2 = 1
      rw [norm_inv, ← mul_pow, mul_inv_cancel₀ hz'.ne',one_pow]
    calc
      _ ≤ ‖z‖^2*(a+11899/50000+(1-a)*s^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hr]) (sq_nonneg _)
      _ = _ := by rw [mul_add,← mul_assoc, mul_comm (‖z‖^2) (1-a),mul_assoc,hprod,mul_one]; ring

/-- Operator consequence of the large-square pinned slice majorant, in the
normalized pinned coordinate chart. -/
theorem schurAglerNorm_pinnedSlice_le_of_largeSquare (d b : Polynomial 2) (a : ℝ)
    (ha : 19/100 ≤ a)
    (h : ∀ z w u : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖u‖ = 1 →
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + (a : ℂ)*u^2‖ ≤ 1) :
    schurAglerNorm (pinnedSlicePolynomial d b (a : ℂ)) ≤ ENNReal.ofReal (61899/50000) := by
  have ha0 : 0 ≤ a := by linarith
  have hweights := (quadraticSlice_envelope_of_largeSquare _ _ a ha (h 1 1 · (by simp) (by simp))).1
  convert schurAglerNorm_pinnedSlice_le d b (a : ℂ) (1-a) (a+11899/50000)
    hweights (by linarith) (by simp [Complex.norm_real, abs_of_nonneg ha0]; norm_num)
    (fun z w hz hw => (quadraticSlice_envelope_of_largeSquare _ _ a ha (h z w · hz hw)).2) using 2
  ring

/-- The large-square majorant is stable under rephasing and positive
rescaling; the square coefficient need not be real. -/
theorem quadraticSlice_envelope_of_largeSquare_scaled (d b a : ℂ) (S : ℝ)
    (hS : 0 < S) (ha : (19/100)*S ≤ ‖a‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+a*z^2‖ ≤ S) :
    0 ≤ S-‖a‖ ∧ ∀ z : ℂ,
      ‖d+b*z+a*z^2‖ ≤ (S-‖a‖)+(‖a‖+(11899/50000)*S)*‖z‖^2 := by
  obtain ⟨u,hu,hu'⟩ := exists_square_phase a
  have hun : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hNorm : ‖u^2*a‖ = ‖a‖ := by rw [norm_mul,norm_pow,hu,one_pow,one_mul]
  have he : u^2*a = (‖a‖ : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hu'
    · have hs := congrArg (fun r : ℝ => r^2) hNorm
      change ‖u^2*a‖^2 = ‖a‖^2 at hs
      rw [Complex.sq_norm,Complex.normSq_apply,hu'] at hs
      simp only [Complex.ofReal_im]
      nlinarith only [hs]
  let A := ‖a‖/S
  let D := d/(S : ℂ)
  let B := b*u/(S : ℂ)
  have hA : 19/100 ≤ A := (le_div_iff₀ hS).2 ha
  have hEval (z : ℂ) : D+B*z+(A : ℂ)*z^2 = (d+b*(u*z)+a*(u*z)^2)/(S : ℂ) := by
    dsimp [D,B,A]
    push_cast
    rw [← he]
    field_simp [hc]
    <;> ring
  have hN (z : ℂ) : ‖D+B*z+(A : ℂ)*z^2‖ = ‖d+b*(u*z)+a*(u*z)^2‖/S := by
    rw [hEval,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
  obtain ⟨hWA,hM⟩ := quadraticSlice_envelope_of_largeSquare D B A hA (by
    intro z hz
    rw [hN,div_le_one hS]
    exact h (u*z) (by rw [norm_mul,hu,hz,mul_one]))
  have hSA : S*A = ‖a‖ := by dsimp [A]; field_simp
  refine ⟨by linarith only [hSA,mul_nonneg hS.le hWA],fun z => ?_⟩
  have hw := hM (z/u)
  rw [hN,show u*(z/u) = z by field_simp [hun], norm_div,hu,div_one] at hw
  have hp := (div_le_iff₀ hS).1 hw
  have ht := congrArg (fun r : ℝ => r*‖z‖^2) hSA
  nlinarith only [hp,hSA,ht]

/-- Operator form of the scaled large-square result in the pinned chart. -/
theorem schurAglerNorm_pinnedSlice_le_of_largeSquare_scaled (d b : Polynomial 2) (a : ℂ)
    (S : ℝ) (hS : 0 < S) (ha : (19/100)*S ≤ ‖a‖)
    (h : ∀ z w u : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖u‖ = 1 →
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + a*u^2‖ ≤ S) :
    schurAglerNorm (pinnedSlicePolynomial d b a) ≤ ENNReal.ofReal ((61899/50000)*S) := by
  have hw := (quadraticSlice_envelope_of_largeSquare_scaled _ _ a S hS ha
      (h 1 1 · (by simp) (by simp))).1
  convert schurAglerNorm_pinnedSlice_le d b a (S-‖a‖) (‖a‖+(11899/50000)*S)
    hw (by positivity) (le_add_of_nonneg_right (by positivity)) (fun z w hz hh =>
      (quadraticSlice_envelope_of_largeSquare_scaled _ _ a S hS ha (h z w · hz hh)).2) using 2
  ring

end Tridisk.MixedDegree
