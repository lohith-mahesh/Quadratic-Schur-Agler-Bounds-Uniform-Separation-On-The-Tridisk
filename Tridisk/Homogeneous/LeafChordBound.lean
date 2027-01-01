import Tridisk.Homogeneous.LeafChordCubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The scalar chord estimate used in extending a homogeneous quadratic
bound across a pendant edge. The comparison at a maximizer is algebraic. -/

namespace Tridisk

open Real

noncomputable section

/-- Exact normalized chord excess in the pendant-coordinate profile. -/
def leafChordExcess (r θ φ : ℝ) : ℝ :=
  (cos (2 * φ) - 1 + r * (cos (θ - φ) - cos θ ^ 2) -
    r ^ 2 * sin θ ^ 2 / 8) / (1 + r)

/-- At an interior critical point in the leaf angle, the coefficient
controlling the sign of the derivative in the mixed-to-square ratio is
strictly positive. The variables are
(s=\sin\varphi,c=\cos\varphi,t=\sin(\theta-\varphi)/c,u=\cos(\theta-\varphi)). -/
private theorem leaf_stationary_factor_pos
    {r s c t u q : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t < 1) (hsu : s < u) (hu1 : u ≤ 1)
    (hsc : s ^ 2 + c ^ 2 = 1) (hut : u ^ 2 + (c * t) ^ 2 = 1)
    (hq : q = c ^ 2 * t + s * u) (hrel : r * t = 4 * s) :
    2 * (r + 2) * (c * t) ^ 2 < (r + 4) * (u + 1 - 2 * s ^ 2) * q ^ 2 := by
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hcs : c ^ 2 = (1 - s) * (1 + s) := by nlinarith only [hsc]
  have hdiff : (1 - s) * (1 - t) ≤ u - s := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + s)
    calc
      (1 - s) * (1 - t) * (1 + s) = c ^ 2 * (1 - t) := by rw [hcs]; ring
      _ ≤ c ^ 2 * (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ht.le ht1'.le]) (sq_nonneg c)
      _ = (u - s) * (u + s) := by
        linear_combination hsc - hut
      _ ≤ (u - s) * (1 + s) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hu1 s) (sub_nonneg.mpr hsu.le)
  have hk0 : (1 - s) * (2 + 2 * s - t) ≤ u + 1 - 2 * s ^ 2 := by
    nlinarith only [hdiff]
  have hk : 0 < u + 1 - 2 * s ^ 2 :=
    lt_of_lt_of_le (mul_pos hs1' (by linarith)) hk0
  have hprod : (2 * s + t) * c ^ 2 ≤ (s + t) * (u + 1 - 2 * s ^ 2) := by
    calc
      (2 * s + t) * c ^ 2 = (1 - s) * ((2 * s + t) * (1 + s)) := by rw [hcs]; ring
      _ ≤ (1 - s) * ((s + t) * (2 + 2 * s - t)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ht.le ht1'.le]) hs1'.le
      _ = (s + t) * ((1 - s) * (2 + 2 * s - t)) := by ring
      _ ≤ (s + t) * (u + 1 - 2 * s ^ 2) := mul_le_mul_of_nonneg_left hk0 (by positivity)
  have hstructure : 2 * (r + 2) * c ^ 2 ≤ (r + 4) * (u + 1 - 2 * s ^ 2) := by
    apply le_of_mul_le_mul_right _ ht
    calc
      (2 * (r + 2) * c ^ 2) * t = 4 * ((2 * s + t) * c ^ 2) := by
        calc
          _ = (2 * (r * t) + 4 * t) * c ^ 2 := by ring
          _ = _ := by rw [hrel]; ring
      _ ≤ 4 * ((s + t) * (u + 1 - 2 * s ^ 2)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = ((r + 4) * (u + 1 - 2 * s ^ 2)) * t := by
        calc
          _ = (4 * s + 4 * t) * (u + 1 - 2 * s ^ 2) := by ring
          _ = (r * t + 4 * t) * (u + 1 - 2 * s ^ 2) := by rw [hrel]
          _ = _ := by ring
  have hqt : t < q := by
    have hst : s * t < s := by simpa using mul_lt_mul_of_pos_left ht1 hs
    have he : q = t + s * (u - s * t) := by linear_combination hq + t * hsc
    rw [he]
    exact lt_add_of_pos_right t (mul_pos hs (sub_pos.mpr (hst.trans hsu)))
  have hqt2 : t ^ 2 < q ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hqt) (show 0 < q + t by linarith)]
  calc
    2 * (r + 2) * (c * t) ^ 2 = (2 * (r + 2) * c ^ 2) * t ^ 2 := by ring
    _ ≤ ((r + 4) * (u + 1 - 2 * s ^ 2)) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hstructure (sq_nonneg t)
    _ < ((r + 4) * (u + 1 - 2 * s ^ 2)) * q ^ 2 :=
      mul_lt_mul_of_pos_left hqt2 (mul_pos (by linarith) hk)

private theorem leaf_max_direction {f : ℝ → ℝ} {a b l u d : ℝ}
    (hm : IsMaxOn f (Set.Icc l u) a) (hd : HasDerivAt f d a)
    (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u) :
    d * (b - a) ≤ 0 := by
  have ht := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc l u).segment_subset ha hb)
  have hh := hm.localize.hasFDerivWithinAt_nonpos
    (hasDerivAt_iff_hasFDerivAt.mp hd).hasFDerivWithinAt ht
  simpa [mul_comm] using hh

private theorem leaf_chord_phi_derivative (r θ φ : ℝ) :
    HasDerivAt (leafChordExcess r θ)
      ((-2 * sin (2 * φ) + r * sin (θ - φ)) / (1 + r)) φ := by
  have h1 := ((hasDerivAt_id' φ).const_mul (2 : ℝ)).cos
  have h2 := ((hasDerivAt_const φ θ).sub (hasDerivAt_id' φ)).cos
  have hh := ((((h1.sub_const 1).add ((h2.sub_const (cos θ ^ 2)).const_mul r)).sub_const
    (r ^ 2 * sin θ ^ 2 / 8)).div_const (1 + r))
  convert hh using 1
  simp [leafChordExcess, mul_comm]

private def leafRatioNumerator (r θ φ : ℝ) : ℝ :=
  cos (θ - φ) - cos (2 * φ) + sin θ ^ 2 * (2 - r) * (r + 4) / 8

private theorem leaf_chord_ratio_derivative (r θ φ : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (fun x => leafChordExcess x θ φ)
      (leafRatioNumerator r θ φ / (1 + r) ^ 2) r := by
  let A := cos (2 * φ) - 1
  let B := cos (θ - φ) - cos θ ^ 2
  let C := sin θ ^ 2 / 8
  have h1 := ((hasDerivAt_const r A).add ((hasDerivAt_id' r).mul_const B)).sub
    (((hasDerivAt_id' r).pow 2).mul_const C)
  have h2 := (hasDerivAt_id' r).const_add (1 : ℝ)
  have hn : (1 + r) ≠ 0 := by positivity
  have hh := h1.div h2 hn
  convert hh using 1
  · funext x
    simp only [leafChordExcess, A, B, C]
    ring
  · dsimp [leafRatioNumerator, A, B, C]
    congr 1
    nlinarith only [sin_sq_add_cos_sq θ]

private theorem leaf_stationary_ratio_factor {r θ φ : ℝ} (hr : 0 ≤ r)
    (hφ : 0 < φ) (hφθ : φ < θ) (hθ : θ < π / 2)
    (hstat : r * sin (θ - φ) = 2 * sin (2 * φ)) :
    ∃ k d : ℝ, 0 < k ∧ 0 < d ∧
      8 * k * leafRatioNumerator r θ φ = (2 - r) * d := by
  let s := sin φ
  let c := cos φ
  let t := sin (θ - φ) / c
  let u := cos (θ - φ)
  have hφ₂ : φ < π / 2 := hφθ.trans hθ
  have hs0 : 0 < s := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hs1 : s < 1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hφ₂
  have hc0 : 0 < c :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ₂⟩
  have hct : c * t = sin (θ - φ) := by
    dsimp [t]
    field_simp
  have ht0 : 0 < t := div_pos
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])) hc0
  have ht1 : t < 1 := by
    apply (div_lt_one hc0).2
    dsimp only [c]
    rw [← sin_pi_div_two_sub]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith)
  have hsu : s < u := by
    dsimp only [s, u]
    rw [← cos_pi_div_two_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      (by linarith)
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq φ
  have hut : u ^ 2 + (c * t) ^ 2 = 1 := by
    rw [hct]
    nlinarith only [sin_sq_add_cos_sq (θ - φ)]
  have hq : sin θ = c ^ 2 * t + s * u := by
    calc
      sin θ = sin (φ + (θ - φ)) := by congr 1; ring
      _ = _ := by
        rw [sin_add, ← hct]
        dsimp only [s, c, u]
        ring
  have hrel : r * t = 4 * s := by
    apply mul_right_cancel₀ hc0.ne'
    have hh := hstat
    rw [sin_two_mul, ← hct] at hh
    nlinarith only [hh]
  have hD := leaf_stationary_factor_pos hr hs0 hs1 ht0 ht1 hsu (cos_le_one _) hsc hut hq hrel
  have hkform : cos (2 * φ) = 1 - 2 * s ^ 2 := by
    rw [cos_two_mul]
    nlinarith only [hsc]
  let k := cos (θ - φ) + cos (2 * φ)
  let d := (r + 4) * k * sin θ ^ 2 - 2 * (r + 2) * sin (θ - φ) ^ 2
  have hk0 : (1 - s) * (1 + 2 * s) < k := by
    dsimp [k]
    rw [hkform]
    nlinarith only [hsu]
  have hk : 0 < k := lt_trans (mul_pos (by linarith) (by linarith)) hk0
  have hd : 0 < d := by
    dsimp [d, k]
    rw [hkform, ← hct]
    dsimp only [u] at hD
    nlinarith only [hD]
  have hdiff : 4 * ((cos (θ - φ)) ^ 2 - (cos (2 * φ)) ^ 2) =
      (r - 2) * (r + 2) * sin (θ - φ) ^ 2 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) hstat
    change (r * sin (θ - φ)) ^ 2 = (2 * sin (2 * φ)) ^ 2 at hsq
    linear_combination 4 * sin_sq_add_cos_sq (θ - φ) - 4 * sin_sq_add_cos_sq (2 * φ) - hsq
  refine ⟨k, d, hk, hd, ?_⟩
  calc
    8 * k * leafRatioNumerator r θ φ =
      8 * (cos (θ - φ) ^ 2 - cos (2 * φ) ^ 2) +
        k * sin θ ^ 2 * (2 - r) * (r + 4) := by
          dsimp [k, leafRatioNumerator]
          ring
    _ = (2 - r) * d := by
      dsimp [d]
      linear_combination 2 * hdiff

private theorem leaf_chord_at_two {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (hθ : θ < π / 2)
    (hstat : sin (θ - φ) = sin (2 * φ)) :
    leafChordExcess 2 θ φ ≤ (7 * sqrt 21 - 27) / 36 := by
  have hc : 0 < cos ((2 * φ + (θ - φ)) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hz : sin ((2 * φ - (θ - φ)) / 2) = 0 := by
    have h := sin_sub_sin (2 * φ) (θ - φ)
    rw [← hstat, sub_self] at h
    have hh := mul_eq_zero.mp h.symm
    exact (mul_eq_zero.mp (hh.resolve_right hc.ne')).resolve_left (by norm_num)
  have hφ' : θ = 3 * φ := by
    have hh := (sin_eq_zero_iff_of_lt_of_lt (x := (2 * φ - (θ - φ)) / 2)
      (by linarith [pi_pos]) (by linarith [pi_pos])).mp hz
    linarith
  let x := cos (2 * φ)
  have hx : 0 ≤ x := by
    dsimp [x]
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).le
  have hθφ : θ - φ = 2 * φ := by linarith
  have ht : cos (2 * θ) = 4 * x ^ 3 - 3 * x := by
    have he : 2 * θ = 3 * (2 * φ) := by linarith
    rw [he, cos_three_mul]
  have hcos : cos θ ^ 2 = (1 + 4 * x ^ 3 - 3 * x) / 2 := by
    have hh := cos_two_mul θ
    rw [ht] at hh
    linarith
  have hgap : leafChordExcess 2 θ φ = (7 * x - 4 * x ^ 3 - 3) / 4 := by
    unfold leafChordExcess
    rw [hθφ]
    change (x - 1 + 2 * (x - cos θ ^ 2) - 2 ^ 2 * sin θ ^ 2 / 8) / (1 + 2) = _
    nlinarith only [hcos, sin_sq_add_cos_sq θ]
  rw [hgap]
  exact leaf_chord_cubic_bound hx

private theorem leaf_chord_cap_nonneg : 0 ≤ (7 * sqrt 21 - 27) / 36 := by
  have hh : (4 : ℝ) < sqrt 21 := (lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

private theorem leaf_chord_max_angle {a θ b : ℝ} (ha0 : 0 < a)
    (hθ0 : 0 < θ) (hθp : θ < π / 2) (hb : b ∈ Set.Icc 0 θ)
    (hbm : IsMaxOn (leafChordExcess a θ) (Set.Icc 0 θ) b) :
    b ∈ Set.Ioo 0 θ ∧ a * sin (θ - b) = 2 * sin (2 * b) := by
  have hphi := leaf_chord_phi_derivative a θ b
  have hbl : 0 < b := by
    by_contra! h
    have he : b = 0 := le_antisymm h hb.1
    have hn := leaf_max_direction hbm hphi hb (show θ ∈ Set.Icc 0 θ from ⟨hθ0.le, le_rfl⟩)
    have hst := sin_pos_of_pos_of_lt_pi hθ0 (by linarith only [hθp, pi_pos])
    rw [he] at hn
    have hp : 0 < (a * sin θ / (1 + a)) * θ := by positivity
    have hn' : (a * sin θ / (1 + a)) * θ ≤ 0 := by simpa using hn
    exact (not_lt_of_ge hn') hp
  have hbh : b < θ := by
    by_contra! h
    have he : b = θ := le_antisymm hb.2 h
    have hn := leaf_max_direction hbm hphi hb (show (0 : ℝ) ∈ Set.Icc 0 θ from ⟨le_rfl, hθ0.le⟩)
    have hst := sin_pos_of_pos_of_lt_pi (by linarith only [hθ0] : 0 < 2 * θ)
      (by linarith only [hθp] : 2 * θ < π)
    rw [he] at hn
    have hp : 0 < ((-2 * sin (2 * θ)) / (1 + a)) * (-θ) :=
      mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity)) (by linarith)
    have hn' : ((-2 * sin (2 * θ)) / (1 + a)) * (-θ) ≤ 0 := by simpa using hn
    exact (not_lt_of_ge hn') hp
  have hstat : a * sin (θ - b) = 2 * sin (2 * b) := by
    have hmφ : IsLocalMax (leafChordExcess a θ) b := hbm.isLocalMax (Icc_mem_nhds hbl hbh)
    have he := hmφ.hasDerivAt_eq_zero hphi
    have hn := (div_eq_zero_iff.mp he).resolve_right (by positivity)
    linarith only [hn]
  exact ⟨⟨hbl, hbh⟩, hstat⟩

private theorem leaf_chord_max_ratio {a θ b : ℝ}
    (ha : a ∈ Set.Icc 0 4) (ha0 : 0 < a) (hbl : 0 < b) (hbh : b < θ) (hθp : θ < π / 2)
    (hstat : a * sin (θ - b) = 2 * sin (2 * b))
    (ham : IsMaxOn (fun x => leafChordExcess x θ b) (Set.Icc 0 4) a) : a = 2 := by
  obtain ⟨k, d, hk, hd, he⟩ := leaf_stationary_ratio_factor ha0.le hbl hbh hθp hstat
  have hratio := leaf_chord_ratio_derivative a θ b ha0.le
  show a = 2
  rcases lt_trichotomy a 2 with h | h | h
  · exfalso
    have hp : 0 < leafRatioNumerator a θ b := by
      have hprod := mul_pos (sub_pos.mpr h) hd
      by_contra! hn
      have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8 * k by positivity) hn
      linarith only [he, hprod, hh]
    have hn := leaf_max_direction ham hratio ha (show (4 : ℝ) ∈ Set.Icc 0 4 by norm_num)
    exact (not_lt_of_ge hn)
      (mul_pos (by positivity) (by linarith : 0 < 4 - a))
  · exact h
  · exfalso
    have hp : leafRatioNumerator a θ b < 0 := by
      have hprod := mul_neg_of_neg_of_pos (show 2 - a < 0 by linarith) hd
      by_contra! hn
      have hh := mul_nonneg (show 0 ≤ 8 * k by positivity) hn
      linarith only [he, hprod, hh]
    have hn := leaf_max_direction ham hratio ha (show (0 : ℝ) ∈ Set.Icc 0 4 by norm_num)
    exact (not_lt_of_ge hn) (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hp
      (by positivity)) (by linarith : 0 - a < 0))

private def leafChordRectangle (θ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 4 ×ˢ Set.Icc 0 θ

private def leafChordRectangleMap (θ : ℝ) (x : ℝ × ℝ) : ℝ :=
  leafChordExcess x.1 θ x.2

private theorem leaf_chord_rectangle_continuous (θ : ℝ) :
    ContinuousOn (leafChordRectangleMap θ) (leafChordRectangle θ) := by
  have hc1 : Continuous (fun x : ℝ × ℝ => cos (2 * x.2)) :=
    continuous_cos.comp (continuous_const.mul continuous_snd)
  have hc2 : Continuous (fun x : ℝ × ℝ => cos (θ - x.2)) :=
    continuous_cos.comp (continuous_const.sub continuous_snd)
  let N (x : ℝ × ℝ) : ℝ := cos (2 * x.2) - 1 +
    x.1 * (cos (θ - x.2) - cos θ ^ 2) - x.1 ^ 2 * sin θ ^ 2 / 8
  let D (x : ℝ × ℝ) : ℝ := 1 + x.1
  have hN : Continuous N :=
    ((hc1.sub continuous_const).add (continuous_fst.mul (hc2.sub continuous_const))).sub
      (((continuous_fst.pow 2).mul continuous_const).div_const 8)
  have hD : Continuous D := continuous_const.add continuous_fst
  have hN' : ContinuousOn N (leafChordRectangle θ) := hN.continuousOn
  have hD' : ContinuousOn D (leafChordRectangle θ) := hD.continuousOn
  have hn (x : ℝ × ℝ) (hx : x ∈ leafChordRectangle θ) : D x ≠ 0 := by
    have hxa : (0 : ℝ) ≤ x.1 := hx.1.1
    dsimp [D]
    positivity
  change ContinuousOn (fun x => N x / D x) (leafChordRectangle θ)
  exact hN'.div hD' hn

private theorem leaf_chord_rectangle_max (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ q ∈ leafChordRectangle θ,
      IsMaxOn (leafChordRectangleMap θ) (leafChordRectangle θ) q := by
  have hK : IsCompact (leafChordRectangle θ) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (leafChordRectangle θ).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, hθ⟩⟩⟩
  exact hK.exists_isMaxOn hKne (leaf_chord_rectangle_continuous θ)

private theorem leaf_chord_bound_on_triangle {r θ φ : ℝ} (hr : r ∈ Set.Icc 0 4)
    (hθ : θ ∈ Set.Icc 0 (π / 2)) (hφ : φ ∈ Set.Icc 0 θ) :
    leafChordExcess r θ φ ≤ (7 * sqrt 21 - 27) / 36 := by
  have hz : 0 ≤ (7 * sqrt 21 - 27) / 36 := leaf_chord_cap_nonneg
  have hθlo := hθ.1
  have hθhi := hθ.2
  rcases eq_or_lt_of_le hθlo with hθ0 | hθ0
  · have hp : φ = 0 := le_antisymm (hφ.2.trans hθ0.symm.le) hφ.1
    simp [← hθ0, hp, leafChordExcess, hz]
  rcases eq_or_lt_of_le hθhi with hθp | hθp
  · refine le_trans ?_ hz
    unfold leafChordExcess
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hr.1])
    rw [hθp, sin_pi_div_two, cos_pi_div_two, cos_pi_div_two_sub, cos_two_mul]
    nlinarith only [sin_sq_add_cos_sq φ, sq_nonneg (sin φ - r / 4)]
  have hmem : (r, φ) ∈ leafChordRectangle θ := ⟨hr, hφ⟩
  obtain ⟨⟨a, b⟩, hab, hm⟩ := leaf_chord_rectangle_max θ hθ0.le
  have he : leafChordExcess r θ φ ≤ leafChordExcess a θ b :=
    isMaxOn_iff.mp hm (r, φ) hmem
  refine he.trans ?_
  have ha : a ∈ Set.Icc 0 4 := hab.1
  have hb : b ∈ Set.Icc 0 θ := hab.2
  rcases eq_or_lt_of_le ha.1 with ha0 | ha0
  · refine le_trans ?_ hz
    simpa [← ha0, leafChordExcess] using sub_nonpos.mpr (cos_le_one (2 * b))
  have hbm : IsMaxOn (leafChordExcess a θ) (Set.Icc 0 θ) b :=
    isMaxOn_iff.mpr fun y hy =>
      isMaxOn_iff.mp hm (a, y) (show (a, y) ∈ leafChordRectangle θ from ⟨ha, hy⟩)
  obtain ⟨⟨hbl, hbh⟩, hstat⟩ := leaf_chord_max_angle ha0 hθ0 hθp hb hbm
  have ham : IsMaxOn (fun x => leafChordExcess x θ b) (Set.Icc 0 4) a :=
    isMaxOn_iff.mpr fun y hy =>
      isMaxOn_iff.mp hm (y, b) (show (y, b) ∈ leafChordRectangle θ from ⟨hy, hb⟩)
  have ha₂ := leaf_chord_max_ratio ha ha0 hbl hbh hθp hstat ham
  rw [ha₂] at hstat ⊢
  exact leaf_chord_at_two hbl hbh hθp (by linarith only [hstat])

/-- The normalized chord estimate for a mixed-to-square ratio at most four. -/
theorem leaf_chord_bound {r θ φ : ℝ} (hr : r ∈ Set.Icc 0 4) (hθ : θ ∈ Set.Icc 0 (π / 2))
    (hφ : φ ∈ Set.Icc 0 (π / 2)) :
    leafChordExcess r θ φ ≤ (7 * sqrt 21 - 27) / 36 := by
  by_cases hp : φ ≤ θ
  · exact leaf_chord_bound_on_triangle hr hθ ⟨hφ.1, hp⟩
  refine le_trans ?_ (leaf_chord_bound_on_triangle hr hθ ⟨hθ.1, le_rfl⟩)
  unfold leafChordExcess
  apply div_le_div_of_nonneg_right _ (by linarith [hr.1])
  have h1 : cos (2 * φ) ≤ cos (2 * θ) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hφ.2]) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (cos_le_one (θ - φ)) hr.1
  rw [sub_self, cos_zero]
  linarith

/-- The other chord formula, for the mixed-to-square ratio at least four. -/
theorem leaf_chord_bound_large {r θ φ : ℝ} (hr : 4 ≤ r)
    (hθ : θ ∈ Set.Icc 0 (π / 2)) (hφ : φ ∈ Set.Icc 0 (π / 2)) :
    (cos (2 * φ) - cos (2 * θ) + r * (cos (θ - φ) - 1)) / (1 + r) ≤
      (7 * sqrt 21 - 27) / 36 := by
  have h4 : (4 : ℝ) ∈ Set.Icc 0 4 := by norm_num
  have he : leafChordExcess 4 θ φ =
      (cos (2 * φ) - cos (2 * θ) + 4 * (cos (θ - φ) - 1)) / 5 := by
    unfold leafChordExcess
    rw [cos_two_mul θ]
    nlinarith only [sin_sq_add_cos_sq θ]
  by_cases hp : φ ≤ θ
  · refine le_trans ?_ (leaf_chord_bound h4 hθ hφ)
    rw [he]
    apply (div_le_div_iff₀ (show 0 < 1 + r by linarith) (by norm_num)).2
    have h1 : cos (2 * θ) ≤ cos (2 * φ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hθ.2]) (by linarith)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (cos_le_one (θ - φ)))]
  · refine le_trans ?_ leaf_chord_cap_nonneg
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
    have h1 : cos (2 * φ) ≤ cos (2 * θ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hφ.2]) (by linarith)
    exact add_nonpos (sub_nonpos.mpr h1)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (cos_le_one _)))

end

end Tridisk

