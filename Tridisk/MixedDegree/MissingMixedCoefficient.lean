import Tridisk.Foundations.TorusMaximum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finsupp.Multiset

/-! The affine geometry for the missing-mixed-coefficient slice estimate. -/

namespace Tridisk

open Complex
open scoped ComplexConjugate Matrix ENNReal

private theorem missingMixed_phase (w : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u := conj w / (‖w‖ : ℂ)
  refine ⟨u, ?_, ?_⟩
  · rw [show u = _ by rfl, norm_div, norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hn]
  · have hnC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    dsimp only [u]
    rw [div_mul_eq_mul_div, mul_comm (conj w) w, Complex.mul_conj, ← Complex.sq_norm,
      Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hnC]

private theorem missingMixed_common_semicircles (v w : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 ≤ (v*z).re ∧ 0 ≤ (w*z).re := by
  obtain ⟨u, hu, hv⟩ := missingMixed_phase v
  let z := I * u
  have hz : ‖z‖ = 1 := by simp [z, norm_mul, hu]
  have hr : (v*z).re = 0 := by
    rw [show v*z = I*(u*v) by dsimp [z]; ring, hv]
    simp [Complex.mul_re]
  by_cases hw : 0 ≤ (w*z).re
  · exact ⟨z,hz, hr.ge,hw⟩
  · refine ⟨-z, by simpa using hz, ?_, ?_⟩
    · simp [hr]
    · simpa using (neg_nonneg.mpr (le_of_not_ge hw))

private theorem missingMixed_affine_norm (a b z : ℂ)
    (hz : ‖z‖ = 1) (hr : 0 ≤ (conj a * b * z).re) :
    ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b*z‖ := by
  have hs : ‖a+b*z‖^2 = ‖a‖^2+‖b*z‖^2+2*(conj a*b*z).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [norm_mul, hz, mul_one] at hs
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 * ‖a+b*z‖ := by positivity
  apply (sq_le_sq₀ (by positivity : 0 ≤ ‖a‖ + ‖b‖) hpos).mp
  rw [mul_pow, h2]
  nlinarith only [hs, hr, sq_nonneg (‖a‖-‖b‖)]

/-- At least one of two affine coefficient sums is small if their pointwise
sum of moduli is bounded. -/
theorem affinePair_min_coeffSum_le_sqrtTwo (a b c d : ℂ) (S : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a+b*z‖+‖c+d*z‖ ≤ S) :
    min (‖a‖+‖b‖) (‖c‖+‖d‖) ≤ S / Real.sqrt 2 := by
  obtain ⟨z,hz,h₁,h₂⟩ := missingMixed_common_semicircles (conj a*b) (conj c*d)
  have ha := missingMixed_affine_norm a b z hz h₁
  have hc := missingMixed_affine_norm c d z hz h₂
  have hm₁ := min_le_left (‖a‖+‖b‖) (‖c‖+‖d‖)
  have hm₂ := min_le_right (‖a‖+‖b‖) (‖c‖+‖d‖)
  let m := min (‖a‖+‖b‖) (‖c‖+‖d‖)
  have hm : 2*m ≤ Real.sqrt 2 * S := by
    calc
      2*m ≤ (‖a‖+‖b‖)+(‖c‖+‖d‖) := by dsimp [m]; linarith only [hm₁,hm₂]
      _ ≤ Real.sqrt 2 * (‖a+b*z‖+‖c+d*z‖) := by rw [mul_add]; exact add_le_add ha hc
      _ ≤ Real.sqrt 2*S := mul_le_mul_of_nonneg_left (h z hz) (Real.sqrt_nonneg _)
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))).2
  change m*Real.sqrt 2 ≤ S
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  apply le_of_mul_le_mul_left ?_ hp
  calc
    Real.sqrt 2 * (m * Real.sqrt 2) = (Real.sqrt 2)^2*m := by ring
    _ = 2*m := by rw [hs]
    _ ≤ Real.sqrt 2*S := hm

/-- The odd part in the two selected coordinates contains exactly the two
affine coefficients when the term mixing those coordinates is absent. -/
theorem missingMixed_affinePair_budget (d : ℂ → ℂ) (a b c e ax ay : ℂ) (S : ℝ)
    (h : ∀ x y z : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      ‖d z + (a+b*z)*x + (c+e*z)*y + ax*x^2 + ay*y^2‖ ≤ S) :
    min (‖a‖+‖b‖) (‖c‖+‖e‖) ≤ S / Real.sqrt 2 := by
  apply affinePair_min_coeffSum_le_sqrtTwo
  intro z hz
  obtain ⟨x,hx,hx'⟩ := missingMixed_phase (a+b*z)
  obtain ⟨y,hy,hy'⟩ := missingMixed_phase (c+e*z)
  let P (x y : ℂ) := d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2
  have hP : ‖P x y‖ ≤ S := h x y z hx hy hz
  have hN : ‖P (-x) (-y)‖ ≤ S := h (-x) (-y) z (by simpa using hx) (by simpa using hy) hz
  have hdiff : P x y - P (-x) (-y) = (2:ℂ)*(x*(a+b*z)+y*(c+e*z)) := by
    dsimp [P]
    ring
  have hh : ‖P x y - P (-x) (-y)‖ ≤ S+S := (norm_sub_le _ _).trans (add_le_add hP hN)
  rw [hdiff, hx', hy', norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg (a+b*z)) (norm_nonneg (c+e*z)))] at hh
  norm_num at hh
  linarith only [hh]

/-- The exterior half of the pinned slice estimate, with a bound on the
linear coefficient. -/
theorem quadraticSlice_exterior_of_linear_bound (d b a : ℂ) (S B : ℝ)
    (hB : ‖b‖ ≤ B) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+a*z^2‖ ≤ S)
    (w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖d+b*w+a*w^2‖ ≤ S-‖a‖+(‖a‖+B/4)*‖w‖^2 := by
  let R : ℝ := ‖w‖
  have hR : 1 ≤ R := hw
  have hRn : R ≠ 0 := ne_of_gt (by linarith : 0 < R)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRn
  let u : ℂ := w/(R : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = _ by rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg w)]
    exact div_self hRn
  have he : w = (R : ℂ)*u := by
    dsimp [u]
    rw [mul_div_cancel₀ _ hRc]
  have hexpand : d+b*w+a*w^2 =
      (d+b*u+a*u^2)+(((R^2-1 : ℝ) : ℂ)*a*u^2+(((R-1 : ℝ) : ℂ)*b*u)) := by
    conv_lhs => rw [he]
    push_cast
    ring
  have h₁ : 0 ≤ R^2-1 := by nlinarith only [hR, sq_nonneg (R-1)]
  have h₂ : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hBt : 0 ≤ B := (norm_nonneg _).trans hB
  have hprice : R-1 ≤ R^2/4 := by nlinarith only [sq_nonneg (R-2)]
  change ‖d+b*w+a*w^2‖ ≤ S-‖a‖+(‖a‖+B/4)*R^2
  rw [hexpand]
  calc
    _ ≤ ‖d+b*u+a*u^2‖ +
        (‖((R^2-1 : ℝ) : ℂ)*a*u^2‖ + ‖((R-1 : ℝ) : ℂ)*b*u‖) :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖d+b*u+a*u^2‖ + ((R^2-1)*‖a‖+(R-1)*‖b‖) := by
      simp only [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg h₁, abs_of_nonneg h₂]
    _ ≤ S + ((R^2-1)*‖a‖+R^2/4*B) := by
      exact add_le_add (h u hu) (add_le_add_left
        ((mul_le_mul_of_nonneg_left hB h₂).trans (mul_le_mul_of_nonneg_right hprice hBt)) _)
    _ = _ := by ring

private theorem missingMixed_square_phase (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^2*z = (‖z‖ : ℂ) := by
  obtain ⟨r, hr, hz⟩ := missingMixed_phase z
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < (2 : ℕ))
  have he := congrArg norm hu
  rw [norm_pow,hr] at he
  exact ⟨u,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he),by rw [hu,hz]⟩

private theorem missingMixed_interior_chord (d b a : ℂ) (S : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+a*z^2‖ ≤ S) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖d+b*z+a*z^2‖ ≤ S-‖a‖+‖a‖*‖z‖^2 := by
  by_cases he : ‖z‖ = 1
  · simpa [he] using h z he
  let P (z : ℂ) := d+b*z+a*z^2
  obtain ⟨η,hη,hphase⟩ := missingMixed_phase (P z)
  obtain ⟨u,hu,hu'⟩ := missingMixed_square_phase (η*a)
  let v := conj u * z
  have hv : ‖v‖ = ‖z‖ := by simp [v,norm_mul,hu]
  have huv : u*v=z := by
    dsimp [v]
    rw [← mul_assoc,Complex.mul_conj,← Complex.sq_norm,hu,one_pow,Complex.ofReal_one,one_mul]
  have hnorm : v.re^2+v.im^2=‖z‖^2 := by
    rw [← hv,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hr₀ : 0 < 1-v.im^2 := by
    have hlt : ‖z‖ < 1 := lt_of_le_of_ne hz he
    have hnormlt : ‖z‖^2 < 1 := by
      simpa using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).2 hlt
    linarith only [hnorm,hnormlt,sq_nonneg v.re]
  let R := Real.sqrt (1-v.im^2)
  have hR : 0 < R := Real.sqrt_pos.2 hr₀
  have hR2 : R^2=1-v.im^2 := Real.sq_sqrt hr₀.le
  have hvr : |v.re| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
    rw [sq_abs,hR2]
    nlinarith only [hnorm,hz,norm_nonneg z]
  let l := (R+v.re)/(2*R)
  have hl₀ : 0 ≤ l := div_nonneg (by linarith only [(abs_le.mp hvr).1]) (by positivity)
  have hl₁ : l ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*R)).2
    (by linarith only [(abs_le.mp hvr).2])
  have hL : l*R+(1-l)*(-R)=v.re := by
    have hh : l*(2*R)=R+v.re := by
      dsimp [l]
      field_simp
    linarith only [hh]
  let U : ℂ := ⟨R,v.im⟩
  let V : ℂ := ⟨-R,v.im⟩
  have hU : ‖U‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [U,Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hR2]
  have hV : ‖V‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [V,Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hR2]
  have hUV₁ : (l:ℂ)*U+(1-(l:ℂ))*V=v := by
    apply Complex.ext
    · simpa [Complex.mul_re,Complex.add_re,Complex.sub_re,U,V] using hL
    · simp [Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.sub_re,U,V] <;> ring
  have hUV₂ : (l:ℂ)*U^2+(1-(l:ℂ))*V^2=v^2+((1-‖z‖^2 : ℝ):ℂ) := by
    apply Complex.ext
    · simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,U,V]
      nlinarith only [hR2,hnorm]
    · simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.sub_re,U,V]
      nlinarith only [congrArg (fun t : ℝ => t * v.im) hL]
  have hZ₁ : (l:ℂ)*(u*U)+(1-(l:ℂ))*(u*V)=z := by
    calc
      _ = u*((l:ℂ)*U+(1-(l:ℂ))*V) := by ring
      _ = z := by rw [hUV₁,huv]
  have hZ₂ : (l:ℂ)*(u*U)^2+(1-(l:ℂ))*(u*V)^2=z^2+u^2*((1-‖z‖^2 : ℝ):ℂ) := by
    calc
      _ = u^2*((l:ℂ)*U^2+(1-(l:ℂ))*V^2) := by ring
      _ = (u*v)^2+u^2*((1-‖z‖^2 : ℝ):ℂ) := by rw [hUV₂]; ring
      _ = _ := by rw [huv]
  have hmean :
      (l:ℂ)*(η*P (u*U))+(1-(l:ℂ))*(η*P (u*V)) =
        (‖P z‖:ℂ)+(‖a‖:ℂ)*((1-‖z‖^2 : ℝ):ℂ) := by
    calc
      _ = η*(d+b*((l:ℂ)*(u*U)+(1-(l:ℂ))*(u*V))+
        a*((l:ℂ)*(u*U)^2+(1-(l:ℂ))*(u*V)^2)) := by dsimp [P]; ring
      _ = η*P z+(u^2*(η*a))*((1-‖z‖^2 : ℝ):ℂ) := by rw [hZ₁,hZ₂]; dsimp [P]; ring
      _ = _ := by rw [hphase,hu',norm_mul,hη,one_mul]
  have hUp : (η*P (u*U)).re ≤ S := (Complex.re_le_norm _).trans (by
    rw [norm_mul,hη,one_mul]
    exact h _ (by rw [norm_mul,hu,hU,mul_one]))
  have hVp : (η*P (u*V)).re ≤ S := (Complex.re_le_norm _).trans (by
    rw [norm_mul,hη,one_mul]
    exact h _ (by rw [norm_mul,hu,hV,mul_one]))
  have hm := congrArg Complex.re hmean
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,zero_mul,zero_sub,
    neg_zero] at hm
  simp only [Complex.mul_re] at hUp hVp
  change ‖P z‖ ≤ _
  linarith only [hm,mul_le_mul_of_nonneg_left hUp hl₀,
    mul_le_mul_of_nonneg_left hVp (sub_nonneg.mpr hl₁)]

/-- The exact weighted interior half of the scalar slice majorant. -/
theorem quadraticSlice_interior_of_torus_norm (d b a : ℂ) (S : ℝ) (_hS : 0 ≤ S)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+a*z^2‖ ≤ S) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖a‖ ≤ S ∧ ‖d+b*z+a*z^2‖ ≤ S-‖a‖+‖a‖*‖z‖^2 := by
  have hh := missingMixed_interior_chord d b a S h 0 (by simp)
  simp at hh
  exact ⟨by linarith only [hh,norm_nonneg d], missingMixed_interior_chord d b a S h z hz⟩

theorem quadraticSlice_envelope_of_linear_bound (d b a : ℂ) (S B : ℝ)
    (hS : 0 ≤ S) (hB : ‖b‖ ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+a*z^2‖ ≤ S) :
    0 ≤ S-‖a‖ ∧ 0 ≤ ‖a‖+B/4 ∧
      ∀ z : ℂ, ‖d+b*z+a*z^2‖ ≤ (S-‖a‖)+(‖a‖+B/4)*‖z‖^2 := by
  have ha := (quadraticSlice_interior_of_torus_norm d b a S hS h 0 (by simp)).1
  have hb₀ : 0 ≤ B := (norm_nonneg b).trans hB
  refine ⟨sub_nonneg.mpr ha, by positivity, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · exact (quadraticSlice_interior_of_torus_norm d b a S hS h z hz).2.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖z‖)) _)
  · exact quadraticSlice_exterior_of_linear_bound d b a S B hB h z (le_of_not_ge hz)

/-- In the absence of the mixed term between the first two variables, one of
those coordinates admits the stated pinned scalar slice majorant. -/
theorem missingMixed_exists_slice_envelope (d : ℂ → ℂ) (a b c e ax ay : ℂ) (S : ℝ)
    (hS : 0 ≤ S)
    (h : ∀ x y z : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      ‖d z + (a+b*z)*x + (c+e*z)*y + ax*x^2 + ay*y^2‖ ≤ S) :
    (0 ≤ S-‖ax‖ ∧ 0 ≤ ‖ax‖+S/(Real.sqrt 2)/4 ∧
      ∀ x y z : ℂ, ‖y‖ = 1 → ‖z‖ = 1 →
        ‖d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2‖ ≤
          S-‖ax‖+(‖ax‖+S/(Real.sqrt 2)/4)*‖x‖^2) ∨
    (0 ≤ S-‖ay‖ ∧ 0 ≤ ‖ay‖+S/(Real.sqrt 2)/4 ∧
      ∀ x y z : ℂ, ‖x‖ = 1 → ‖z‖ = 1 →
        ‖d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2‖ ≤
          S-‖ay‖+(‖ay‖+S/(Real.sqrt 2)/4)*‖y‖^2) := by
  have hh := missingMixed_affinePair_budget d a b c e ax ay S h
  by_cases hab : ‖a‖+‖b‖ ≤ ‖c‖+‖e‖
  · have hb : ‖a‖+‖b‖ ≤ S / Real.sqrt 2 := by rwa [min_eq_left hab] at hh
    have hslice (y z : ℂ) (hy : ‖y‖=1) (hz : ‖z‖=1) :=
      quadraticSlice_envelope_of_linear_bound
        (d z+(c+e*z)*y+ay*y^2) (a+b*z) ax S (S/Real.sqrt 2) hS
        ((norm_add_le _ _).trans (by simpa [norm_mul, hz] using hb)) (fun x hx => by
          convert h x y z hx hy hz using 2 <;> ring)
    have hn := hslice 1 1 norm_one norm_one
    refine Or.inl ⟨hn.1, hn.2.1, fun x y z hy hz => ?_⟩
    convert (hslice y z hy hz).2.2 x using 2 <;> ring
  · have hb : ‖c‖+‖e‖ ≤ S / Real.sqrt 2 := by rwa [min_eq_right (le_of_not_ge hab)] at hh
    have hslice (x z : ℂ) (hx : ‖x‖=1) (hz : ‖z‖=1) :=
      quadraticSlice_envelope_of_linear_bound
        (d z+(a+b*z)*x+ax*x^2) (c+e*z) ay S (S/Real.sqrt 2) hS
        ((norm_add_le _ _).trans (by simpa [norm_mul, hz] using hb)) (fun y hy => by
          convert h x y z hx hy hz using 2 <;> ring)
    have hn := hslice 1 1 norm_one norm_one
    refine Or.inr ⟨hn.1, hn.2.1, fun x y z hx hz => ?_⟩
    convert (hslice x z hx hz).2.2 y using 2 <;> ring

private noncomputable def missingVar (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
private noncomputable def missingSquare (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 2
private noncomputable def missingPair (i j : Fin 3) : Fin 3 →₀ ℕ := missingVar i + missingVar j

private theorem missingMixed_supported_exponents (p : Polynomial 3) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ p.support) (hp : p.totalDegree ≤ 2) :
    m = 0 ∨ (∃ i : Fin 3, m = missingVar i) ∨
      (∃ i : Fin 3, m = missingSquare i) ∨
      (∃ i j : Fin 3, i ≠ j ∧ m = missingPair i j) := by
  classical
  let s := Finsupp.toMultiset m
  have h : s.card ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree hm).trans hp
  interval_cases hs : s.card
  · left
    apply Multiset.toFinsupp.symm.injective
    exact (Multiset.card_eq_zero.mp hs).trans (by simp)
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hs
    right; left
    refine ⟨i, Multiset.toFinsupp.symm.injective ?_⟩
    simpa [missingVar, s] using hi
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hs
    have hj : m = missingPair i j := by
      apply Multiset.toFinsupp.symm.injective
      simpa [s, missingPair, missingVar, Finsupp.toMultiset_add] using hij
    by_cases he : i = j
    · subst j
      right; right; left
      exact ⟨i, hj.trans (by simp [missingPair, missingVar, missingSquare, ← Finsupp.single_add])⟩
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, he, hj⟩))

private theorem missingMixed_forall_fin3 (P : Fin 3 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem missingMixed_polynomial_expansion (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hm : p.coeff (missingPair 0 1) = 0) :
    p =
      MvPolynomial.monomial 0 (p.coeff 0) +
      MvPolynomial.monomial (missingVar 0) (p.coeff (missingVar 0)) +
      MvPolynomial.monomial (missingVar 1) (p.coeff (missingVar 1)) +
      MvPolynomial.monomial (missingVar 2) (p.coeff (missingVar 2)) +
      MvPolynomial.monomial (missingSquare 0) (p.coeff (missingSquare 0)) +
      MvPolynomial.monomial (missingSquare 1) (p.coeff (missingSquare 1)) +
      MvPolynomial.monomial (missingSquare 2) (p.coeff (missingSquare 2)) +
      MvPolynomial.monomial (missingPair 0 2) (p.coeff (missingPair 0 2)) +
      MvPolynomial.monomial (missingPair 1 2) (p.coeff (missingPair 1 2)) := by
  classical
  ext m
  by_cases hmem : m ∈ p.support
  · rcases missingMixed_supported_exponents p hmem hp with rfl | ⟨i,rfl⟩ |
      ⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩
    · norm_num [MvPolynomial.coeff_monomial, missingSquare, missingPair, missingVar,
        Finsupp.ext_iff, missingMixed_forall_fin3, Finsupp.single_apply, Fin.ext_iff] <;> rfl
    · fin_cases i <;> norm_num [MvPolynomial.coeff_monomial, missingSquare, missingPair, missingVar,
        Finsupp.ext_iff, missingMixed_forall_fin3, Finsupp.single_apply, Fin.ext_iff] <;> rfl
    · fin_cases i <;> norm_num [MvPolynomial.coeff_monomial, missingSquare, missingPair, missingVar,
        Finsupp.ext_iff, missingMixed_forall_fin3, Finsupp.single_apply, Fin.ext_iff] <;> rfl

    · have hc01 : missingPair 1 0 = missingPair 0 1 := by simp [missingPair,add_comm]
      have hc02 : missingPair 2 0 = missingPair 0 2 := by simp [missingPair,add_comm]
      have hc12 : missingPair 2 1 = missingPair 1 2 := by simp [missingPair,add_comm]
      fin_cases i <;> fin_cases j <;> first | contradiction |
        (simp only [hc01,hc02,hc12]
         norm_num [MvPolynomial.coeff_monomial, missingSquare, missingPair, missingVar,
           Finsupp.ext_iff, missingMixed_forall_fin3, Finsupp.single_apply, Fin.ext_iff] <;> simp_all [add_comm])
  · have hzero : p.coeff m = 0 := MvPolynomial.not_mem_support_iff.mp hmem
    have hc (a : Fin 3 →₀ ℕ) :
        (MvPolynomial.monomial a (p.coeff a)).coeff m = 0 := by
      by_cases e : a = m
      · subst a
        simp [hzero]
      · simp [MvPolynomial.coeff_monomial, e, Ne.symm e]
    simp only [MvPolynomial.coeff_add,hzero,hc,add_zero]

/-- The canonical missing-edge coefficient chart, in evaluation-friendly X notation. -/
theorem missingMixed_polynomial_X_chart (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hm : p.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0) :
    let ov (j : Fin 3) := p.coeff (Finsupp.single j 1)
    let oq (j : Fin 3) := p.coeff (Finsupp.single j 2)
    let oe (j : Fin 3) := p.coeff (Finsupp.single j 1 + Finsupp.single 2 1)
    p = MvPolynomial.C (p.coeff 0) +
      MvPolynomial.C (ov 0) * MvPolynomial.X 0 +
      MvPolynomial.C (ov 1) * MvPolynomial.X 1 +
      MvPolynomial.C (ov 2) * MvPolynomial.X 2 +
      MvPolynomial.C (oq 0) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (oq 1) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (oq 2) * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (oe 0) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C (oe 1) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  have hmul (i j : Fin 3) (q : ℂ) : MvPolynomial.C q * MvPolynomial.X i * MvPolynomial.X j =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) q := by
    rw [MvPolynomial.C_mul_X_eq_monomial,MvPolynomial.monomial_add_single,pow_one]
  dsimp
  rw [hmul,hmul]
  simp only [MvPolynomial.C_mul_X_eq_monomial,MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [MvPolynomial.C_apply]
  exact missingMixed_polynomial_expansion p hp hm

/-- Explicit torus slice envelope for the canonical absent mixed term. -/
theorem missingMixed_has_torus_envelope (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hm : p.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0) :
    ∃ i : Fin 3, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      A+C = (1+1/(4*Real.sqrt 2))*(polydiskNorm p).toReal ∧
      ∀ z : Torus 3, ∀ w : ℂ,
        ‖MvPolynomial.eval (Function.update z.val i w) p‖ ≤ A+C*‖w‖^2 := by
  let S := (polydiskNorm p).toReal
  let d (z : ℂ) := p.coeff 0 + p.coeff (missingVar 2)*z + p.coeff (missingSquare 2)*z^2
  let a := p.coeff (missingVar 0)
  let b := p.coeff (missingPair 0 2)
  let c := p.coeff (missingVar 1)
  let e := p.coeff (missingPair 1 2)
  let ax := p.coeff (missingSquare 0)
  let ay := p.coeff (missingSquare 1)
  have hEval (x y z : ℂ) :
      MvPolynomial.eval (![x,y,z] : Fin 3 → ℂ) p =
        d z + (a+b*z)*x + (c+e*z)*y + ax*x^2 + ay*y^2 := by
    conv_lhs => rw [missingMixed_polynomial_expansion p hp hm]
    simp [MvPolynomial.eval_monomial, a,b,c,e,ax,ay,d,missingVar,missingSquare,
      missingPair,Finsupp.prod_add_index,Finsupp.prod_single_index,pow_add] <;> ring
  have hfin : polydiskNorm p ≠ ⊤ := by rw [polydiskNorm_eq_torusNorm]; exact (torusNorm_lt_top p).ne
  have hT (x y z : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
      ‖d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2‖ ≤ S := by
    rw [← hEval]
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    rw [polydiskNorm_eq_torusNorm]
    let w : Torus 3 := ⟨![x,y,z], by
      intro i
      fin_cases i <;> simp [hx,hy,hz]⟩
    exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval t.val p‖) w
  have hsum (A : ℝ) : (S-A)+(A+S/(Real.sqrt 2)/4) =
      (1+1/(4*Real.sqrt 2))*S := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    field_simp [hs]
    <;> ring
  rcases missingMixed_exists_slice_envelope d a b c e ax ay S ENNReal.toReal_nonneg hT with
    ⟨hA,hC,hx⟩ | ⟨hA,hC,hy⟩
  · refine ⟨0, S-‖ax‖,‖ax‖+S/(Real.sqrt 2)/4,hA,hC,hsum _,fun z w => ?_⟩
    have hv : Function.update z.val (0 : Fin 3) w = ![w,z.val 1,z.val 2] := by
      funext i
      fin_cases i <;> simp
    rw [hv,hEval]
    exact hx _ _ _ (z.property 1) (z.property 2)
  · refine ⟨1, S-‖ay‖,‖ay‖+S/(Real.sqrt 2)/4,hA,hC,hsum _,fun z w => ?_⟩
    have hv : Function.update z.val (1 : Fin 3) w = ![z.val 0,w,z.val 2] := by
      funext i
      fin_cases i <;> simp
    rw [hv,hEval]
    exact hy _ _ _ (z.property 0) (z.property 2)

private theorem missingMixed_polydiskNorm_rename_le (p : Polynomial 3) (f : Fin 3 → Fin 3) :
    polydiskNorm (MvPolynomial.rename f p) ≤ polydiskNorm p := by
  simp only [polydiskNorm_eq_torusNorm]
  refine iSup_le fun z => ?_
  let w : Torus 3 := ⟨z.val ∘ f, fun i => z.property (f i)⟩
  rw [MvPolynomial.eval_rename]
  exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval t.val p‖) w

private theorem missingMixed_rename_inverse (p : Polynomial 3) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename σ.symm (MvPolynomial.rename σ p) = p := by
  rw [MvPolynomial.rename_rename,
    show (σ.symm ∘ σ : Fin 3 → Fin 3) = id by funext j; simp,
    MvPolynomial.rename_id]
  rfl

/-- The pinned scalar envelope for two arbitrary distinct indices. -/
theorem missingMixedCoefficient_torus_envelope (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (i j : Fin 3) (hij : i ≠ j)
    (hm : p.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0) :
    ∃ k : Fin 3, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      A+C = (1+1/(4*Real.sqrt 2))*(polydiskNorm p).toReal ∧
      ∀ z : Torus 3, ∀ w : ℂ,
        ‖MvPolynomial.eval (Function.update z.val k w) p‖ ≤ A+C*‖w‖^2 := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap i 0
  have hei : e i = 0 := Equiv.swap_apply_left _ _
  have hej : e j ≠ 0 := by
    rw [← hei]
    exact fun h => hij (e.injective h).symm
  let σ : Equiv.Perm (Fin 3) := e.trans (Equiv.swap (e j) 1)
  have hsi : σ i = 0 := by
    change Equiv.swap (e j) 1 (e i) = 0
    rw [hei, Equiv.swap_apply_of_ne_of_ne (Ne.symm hej) (by decide)]
  have hsj : σ j = 1 := Equiv.swap_apply_left _ _
  let q := MvPolynomial.rename σ p
  have hqdeg : q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_rename_le σ p).trans hp
  have hqcoeff : q.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0 := by
    have hh := MvPolynomial.coeff_rename_mapDomain σ σ.injective p
      (Finsupp.single i 1 + Finsupp.single j 1)
    rwa [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single,hsi,hsj,hm]
      at hh
  have hback : MvPolynomial.rename σ.symm q = p := missingMixed_rename_inverse p σ
  have hnorm : polydiskNorm q = polydiskNorm p := by
    refine le_antisymm (missingMixed_polydiskNorm_rename_le p σ) ?_
    rw [← hback]
    exact missingMixed_polydiskNorm_rename_le q σ.symm
  obtain ⟨k,A,C,hA,hC,hcost,hdom⟩ := missingMixed_has_torus_envelope q hqdeg hqcoeff
  rw [hnorm] at hcost
  refine ⟨σ.symm k,A,C,hA,hC,hcost,fun z w => ?_⟩
  let zz : Torus 3 := ⟨z.val ∘ σ.symm,fun l => z.property (σ.symm l)⟩
  have hv : (Function.update zz.val k w) ∘ σ = Function.update z.val (σ.symm k) w := by
    funext l
    by_cases hl : σ l = k
    · have hl' : l = σ.symm k := (σ.eq_symm_apply).mpr hl
      change Function.update zz.val k w (σ l) = _
      rw [hl, Function.update_self, hl', Function.update_self]
    · have hl' : l ≠ σ.symm k := fun h => hl (by simp [h])
      simp [zz,Function.comp_apply,Function.update_of_ne hl,Function.update_of_ne hl']
  have hh := hdom zz w
  change ‖MvPolynomial.eval (Function.update zz.val k w) (MvPolynomial.rename σ p)‖ ≤ _ at hh
  rwa [MvPolynomial.eval_rename,hv] at hh

end Tridisk
