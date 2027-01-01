import Tridisk.MixedDegree.PinnedSliceRadial

/-! Soundness of the radial interval arithmetic in the uniform pinned-slice
certificate. All numerical bounds are outward bounds: values may be rounded
before calling the interval theorems. -/

namespace Tridisk.MixedDegree

/-- The exact maximum of the radial factor on the interval. -/
noncomputable def pinnedSliceRadialProduct (l r : ℝ) : ℝ :=
  let t := max l (min (1/2) r)
  t*(1-t)

theorem pinnedSlice_radial_product_le (l r s : ℝ) (hls : l ≤ s) (hsr : s ≤ r) :
    s*(1-s) ≤ pinnedSliceRadialProduct l r := by
  unfold pinnedSliceRadialProduct
  dsimp only
  by_cases hr : r ≤ 1/2
  · rw [min_eq_right hr, max_eq_right (hls.trans hsr)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ 1-r-s by linarith)]
  · by_cases hl : 1/2 ≤ l
    · rw [min_eq_left (le_of_not_ge hr), max_eq_left hl]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hls) (show 0 ≤ l+s-1 by linarith)]
    · rw [min_eq_left (le_of_not_ge hr), max_eq_right (le_of_not_ge hl)]
      nlinarith only [sq_nonneg (s-1/2)]

theorem pinnedSliceRadialGain_le_radiusProduct (a s : ℝ) (b d : ℂ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ s*(1-s) := by
  have hb := norm_linearCoefficient_le_one_of_torus (a : ℂ) b d hpp
  have hp : 0 ≤ s*(1-s) := mul_nonneg hs (sub_nonneg.mpr hs')
  exact (pinnedSliceRadialGain_le a s b d ha hs hs' hpp).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hp)

/-- The cell bound produced using one interpolation parameter. In the Python
certificate, `lead` is rounded down, `corr` up, `key` down, and `prod` up.
The square root is bounded from below by the nonnegative rational `q`;
the certificate needs only the squared inequality. -/
theorem pinnedSliceRadialGain_le_interval
    (a al l r s h q lead corr key prod out : ℝ) (b d : ℂ)
    (hal₀ : 0 ≤ al) (hal : al ≤ a) (hl : 0 ≤ l) (hls : l ≤ s) (hsr : s ≤ r)
    (hr : r < 1) (hh : 0 < h) (hh' : h < 1) (hq : 0 ≤ q)
    (hqsq : q^2 ≤ 1+(h^2/(1-h^2))*(1-r^2))
    (hlead : lead ≤ (1+l)*2*h/(1+h*r))
    (hcorr : (1+r)*(h^2/(1-h^2))/(1+q) ≤ corr)
    (hkey : key ≤ lead*al-corr) (hkey₁ : key ≤ 1)
    (hprod : pinnedSliceRadialProduct l r ≤ prod)
    (hout : prod*(1-max key 0) ≤ out)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ out := by
  have hs := hl.trans hls
  have hr₀ := hs.trans hsr
  have ha := hal₀.trans hal
  have hs' := hsr.trans_lt hr
  have hhs : 0 < 1+h*s := by positivity
  have hhr : 0 < 1+h*r := by positivity
  have hhden : 0 < 1-h^2 := by
    nlinarith only [mul_pos (show 0 < 1-h by linarith) (show 0 < 1+h by positivity)]
  let v := h^2/(1-h^2)
  have hv : 0 ≤ v := div_nonneg (sq_nonneg _) hhden.le
  have hrs : s^2 ≤ r^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ r+s by positivity)]
  have hsr₀ : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs'.le) (show 0 ≤ 1+s by positivity)]
  have hrad : 0 ≤ 1+v*(1-s^2) := by positivity
  let Q := Real.sqrt (1+v*(1-s^2))
  have hqQ : q ≤ Q := (Real.le_sqrt hq hrad).2
    (hqsq.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hrs 1) hv) 1))
  have hK : (1+s)*v/(1+Q) ≤ corr := by
    have hQ : 0 ≤ Q := Real.sqrt_nonneg _
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (1+s)*v)
      (by positivity : 0 < 1+q) (add_le_add_left hqQ 1)).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hv)
      (by positivity : 0 ≤ 1+q)).trans hcorr
  have hN : (1+l)*2*h ≤ (1+s)*2*h := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hh.le
  have hA : lead ≤ (1+s)*2*h/(1+h*s) := by
    apply hlead.trans
    refine (div_le_div_of_nonneg_right hN hhr.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hhs
      (add_le_add_left (mul_le_mul_of_nonneg_left hsr hh.le) 1)
  have hNneg : 0 ≤ (1+s)*2*h/(1+h*s) := by positivity
  have hA' : lead*al ≤ 2*h*a*(1+s)/(1+h*s) := by
    calc
      _ ≤ ((1+s)*2*h/(1+h*s))*al := mul_le_mul_of_nonneg_right hA hal₀
      _ ≤ ((1+s)*2*h/(1+h*s))*a := mul_le_mul_of_nonneg_left hal hNneg
      _ = _ := by ring
  have hp : 0 ≤ s*(1-s) := mul_nonneg hs (sub_nonneg.mpr hs'.le)
  have hh1 : pinnedSliceRadialGain a b d s ≤ s*(1-s)*(1-key) := by
    have hi := pinnedSliceRadialGain_le_interpolation a s h b d ha hs hs' hh hh' hpp
    change pinnedSliceRadialGain a b d s ≤ s*(1-s)*
      (1-2*h*a*(1+s)/(1+h*s)+(1+s)*v/(1+Q)) at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (by linarith only [hA',hK,hkey]) hp)
  have hf : pinnedSliceRadialGain a b d s ≤ s*(1-s)*(1-max key 0) := by
    by_cases hk : 0 ≤ key
    · simpa only [max_eq_left hk] using hh1
    · simpa only [max_eq_right (le_of_not_ge hk), sub_zero,mul_one] using
        pinnedSliceRadialGain_le_radiusProduct a s b d ha hs hs'.le hpp
  have hnonneg : 0 ≤ 1-max key 0 := sub_nonneg.mpr (max_le hkey₁ zero_le_one)
  exact hf.trans (((mul_le_mul_of_nonneg_right
    ((pinnedSlice_radial_product_le l r s hls hsr).trans hprod) hnonneg)).trans hout)

/-- Only the middle band can contribute a positive exterior shift. -/
theorem pinnedSliceRadialGain_le_of_off_band (a s : ℝ) (b d : ℂ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hout : s ≤ 7/20 ∨ 13/20 ≤ s)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ 91/400 := by
  apply (pinnedSliceRadialGain_le_radiusProduct a s b d ha hs hs' hpp).trans
  rcases hout with ho | ho
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ 13/20-s by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ s-7/20 by linarith)]

/-- The large-square cutoff already has a single exact radial certificate:
one interpolation parameter suffices on the whole contributing band. -/
theorem pinnedSliceRadialGain_le_of_large_square (a s : ℝ) (b d : ℂ)
    (ha : 19/100 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ 59/250 := by
  by_cases hh : 7/20 ≤ s ∧ s ≤ 13/20
  · apply pinnedSliceRadialGain_le_interval a (19/100) (7/20) (13/20) s
      (1/5) 1 (477/1000) (11/320) (7/125) (1/4) (59/250) b d
      (by norm_num) ha (by norm_num) hh.1 hh.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pinnedSliceRadialProduct, min_def, max_def]) (by norm_num [max_def]) hpp
  · push_neg at hh
    have h : s ≤ 7/20 ∨ 13/20 ≤ s := by
      by_cases hh' : 7/20 ≤ s
      · exact Or.inr (hh hh').le
      · exact Or.inl (le_of_not_ge hh')
    exact (pinnedSliceRadialGain_le_of_off_band a s b d
      (by linarith) hs hs' h hpp).trans (by norm_num)

/-- The sharp per-cell cap uses both the current maximum gain bound `m` and
the radial interval estimate `upper`, before dividing by the smallest
possible positive denominator. -/
theorem pinnedSliceShift_le_interval (f m upper g s r : ℝ)
    (hf : f ≤ m) (hup : f ≤ upper) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r < 1) :
    max (f-g) 0/(1-s^2) ≤ max (min m upper-g) 0/(1-r^2) := by
  have hr₀ := hs.trans hsr
  have hden : 0 < 1-r^2 := by
    nlinarith only [mul_pos (show 0 < 1-r by linarith) (show 0 < 1+r by positivity)]
  have hdenle : 1-r^2 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ r+s by positivity)]
  have hfm : max (f-g) 0 ≤ max (min m upper-g) 0 :=
    max_le_max (sub_le_sub_right (le_min hf hup) g) le_rfl
  exact (div_le_div_of_nonneg_right hfm (hden.le.trans hdenle)).trans
    (div_le_div_of_nonneg_left (le_max_right _ _) hden hdenle)

/-- A finite radial certificate can select either bound on every interval:
cap the radial gain directly if that is smaller than `m`, or cap the current
box's `m` otherwise. This is the case split behind the two sorted-table maxima. -/
theorem pinnedSliceShift_le_of_interval_caps (f m upper g s r cap : ℝ)
    (hf : f ≤ m) (hup : f ≤ upper) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r < 1)
    (hlo : upper ≤ m → max (upper-g) 0/(1-r^2) ≤ cap)
    (hhi : m ≤ upper → max (m-g) 0/(1-r^2) ≤ cap) :
    max (f-g) 0/(1-s^2) ≤ cap := by
  apply (pinnedSliceShift_le_interval f m upper g s r hf hup hs hsr hr).trans
  rcases le_total upper m with h | h
  · simpa only [min_eq_right h] using hlo h
  · simpa only [min_eq_left h] using hhi h

/-- Transfer a collection of certified radial intervals to a pointwise
global bound on the exterior weight shift. Values outside the contributing
band are discharged analytically. -/
theorem pinnedSliceShift_le_of_radial_cover {ι : Type*}
    (a m g cap : ℝ) (b d : ℂ) (L R U : ι → ℝ)
    (ha : 0 ≤ a) (hg : 91/400 ≤ g) (hcap : 0 ≤ cap)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hf : ∀ s, 0 ≤ s → s < 1 → pinnedSliceRadialGain a b d s ≤ m)
    (hcover : ∀ s, 7/20 ≤ s → s ≤ 13/20 → ∃ i, L i ≤ s ∧ s ≤ R i)
    (hr : ∀ i, R i < 1)
    (hu : ∀ i s, L i ≤ s → s ≤ R i → pinnedSliceRadialGain a b d s ≤ U i)
    (hc : ∀ i, max (min m (U i)-g) 0/(1-(R i)^2) ≤ cap)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    max (pinnedSliceRadialGain a b d s-g) 0/(1-s^2) ≤ cap := by
  by_cases h : 7/20 ≤ s ∧ s ≤ 13/20
  · obtain ⟨i, hl, hright⟩ := hcover s h.1 h.2
    exact (pinnedSliceShift_le_interval _ m (U i) g s (R i)
      (hf s hs hs') (hu i s hl hright) hs hright (hr i)).trans (hc i)
  · have ho : s ≤ 7/20 ∨ 13/20 ≤ s := by
      by_cases hh : 7/20 ≤ s
      · exact Or.inr (le_of_not_ge (fun hz => h ⟨hh,hz⟩))
      · exact Or.inl (le_of_not_ge hh)
    have hg' := (pinnedSliceRadialGain_le_of_off_band a s b d ha hs hs'.le ho hpp).trans hg
    simpa only [max_eq_right (sub_nonpos.mpr hg'), zero_div] using hcap

/-- A shift bound implies the reversed exterior majorant. This is the
algebraic redistribution from (4.3); it does not assume that the selected
shift is attained as a maximum. -/
theorem norm_pinnedSlice_reversed_le_of_shift (a g β s : ℝ) (b d : ℂ)
    (hs : 0 ≤ s) (hs' : s < 1)
    (hshift : max (pinnedSliceRadialGain a b d s-g) 0/(1-s^2) ≤ β) :
    ‖(a : ℂ)+b*(s : ℂ)+d*(s : ℂ)^2‖ ≤ (a+g+β)+(1-a-β)*s^2 := by
  have hden : 0 < 1-s^2 := by
    nlinarith only [mul_pos (show 0 < 1-s by linarith) (show 0 < 1+s by positivity)]
  have he := (le_max_left (pinnedSliceRadialGain a b d s-g) 0).trans
    ((div_le_iff₀ hden).1 hshift)
  unfold pinnedSliceRadialGain at he
  linarith only [he, show (a+g+β)+(1-a-β)*s^2 = a+(1-a)*s^2+g+β*(1-s^2) by ring]

/-- Reversal and radial rephasing preserve the unit-circle hypothesis. -/
theorem norm_pinnedSlice_reversed_phase_le (d b : ℂ) (a : ℝ)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+(a : ℂ)*z^2‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖ = 1) (v : ℂ) (hv : ‖v‖ = 1) :
    ‖(a : ℂ)+(b*t)*v+(d*t^2)*v^2‖ ≤ 1 := by
  let w := t*v
  have hw : ‖w‖ = 1 := by dsimp [w]; rw [norm_mul,ht,hv,mul_one]
  have hwn : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
  have hr := hpp w⁻¹ (by rw [norm_inv,hw,inv_one])
  have he : (a : ℂ)+(b*t)*v+(d*t^2)*v^2 =
      w^2*(d+b*w⁻¹+(a : ℂ)*(w⁻¹)^2) := by
    rw [show (a : ℂ)+(b*t)*v+(d*t^2)*v^2 = (a : ℂ)+b*w+d*w^2 by dsimp [w]; ring]
    field_simp [hwn]
    <;> ring
  rwa [he,norm_mul,norm_pow,hw,one_pow,one_mul]

/-- A radial shift bound for every phase gives the pinned envelope on the
whole exterior of the disk. The equality case on the circle follows
directly from its scalar norm bound. -/
theorem norm_pinnedSlice_exterior_le_of_shift (d b : ℂ) (a g β : ℝ)
    (hg : 0 ≤ g)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+(a : ℂ)*z^2‖ ≤ 1)
    (hshift : ∀ t : ℂ, ‖t‖ = 1 → ∀ s : ℝ, 0 ≤ s → s < 1 →
      max (pinnedSliceRadialGain a (b*t) (d*t^2) s-g) 0/(1-s^2) ≤ β)
    (w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖d+b*w+(a : ℂ)*w^2‖ ≤ (1-a-β)+(a+g+β)*‖w‖^2 := by
  rcases lt_or_eq_of_le hw with hstrict | hface
  · have hw0 : 0 < ‖w‖ := zero_lt_one.trans hstrict
    have hwn : w ≠ 0 := norm_pos_iff.mp hw0
    let u := w⁻¹
    let s := ‖u‖
    have hs : 0 < s := norm_pos_iff.mpr (inv_ne_zero hwn)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hs' : s < 1 := by
      change ‖w⁻¹‖ < 1
      rw [norm_inv, inv_lt_one₀ hw0]
      exact hstrict
    let t := u/(s : ℂ)
    have ht : ‖t‖ = 1 := by
      rw [show t = _ by rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.le, div_self hs.ne']
    have hts : t*(s : ℂ) = u := by dsimp [t]; exact div_mul_cancel₀ _ hsc
    have hr := norm_pinnedSlice_reversed_le_of_shift a g β s (b*t) (d*t^2)
      hs.le hs' (hshift t ht s hs.le hs')
    rw [show (a : ℂ)+b*t*(s : ℂ)+d*t^2*(s : ℂ)^2 =
      (a : ℂ)+b*u+d*u^2 by rw [← hts]; ring] at hr
    have he : d+b*w+(a : ℂ)*w^2 = w^2*((a : ℂ)+b*u+d*u^2) := by
      dsimp [u]
      field_simp [hwn]
      <;> ring
    have hprod : ‖w‖^2 * s^2 = 1 := by
      change ‖w‖^2 * ‖w⁻¹‖^2 = 1
      rw [norm_inv, ← mul_pow, mul_inv_cancel₀ hw0.ne',one_pow]
    rw [he,norm_mul,norm_pow]
    calc
      _ ≤ ‖w‖^2*((a+g+β)+(1-a-β)*s^2) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = (1-a-β)*(‖w‖^2*s^2)+(a+g+β)*‖w‖^2 := by ring
      _ = _ := by rw [hprod,mul_one]
  · rw [← hface]
    exact (hpp w hface.symm).trans (by nlinarith only [hg])

end Tridisk.MixedDegree
