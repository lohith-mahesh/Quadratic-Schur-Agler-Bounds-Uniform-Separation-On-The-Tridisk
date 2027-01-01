import Tridisk.Homogeneous.LeafChordBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The pendant-coordinate profile lies within the exact chord margin.
A scalar phase attaining at least the chord can be chosen directly,
without an appeal to concavity of the profile. -/

namespace Tridisk

open Real

noncomputable section

/-- The endpoint chord for a normalized leaf square coefficient \(1\) and
mixed coefficient \(r\). The argument is the squared real-part mass. -/
def leafProfileChord (r h : ℝ) : ℝ :=
  if r ≤ 4 then 1 + r * h + r ^ 2 * (1 - h) / 8 else r - 1 + 2 * h

private theorem exists_leaf_quadrant_angle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 + y ^ 2 = 1) :
    ∃ φ ∈ Set.Icc 0 (π / 2), cos φ = x ∧ sin φ = y := by
  have hy1 : y ≤ 1 := by nlinarith only [h, sq_nonneg x, sq_nonneg (y - 1)]
  have he : 1 - y ^ 2 = x ^ 2 := by linarith only [h]
  refine ⟨arcsin y, ⟨arcsin_nonneg.mpr hy, arcsin_le_pi_div_two _⟩, ?_, ?_⟩
  · rw [cos_arcsin, he, sqrt_sq_eq_abs, abs_of_nonneg hx]
  · exact sin_arcsin (by linarith) hy1

theorem leaf_profile_le_chord_add {r u v x y : ℝ} (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (huv : u ^ 2 + v ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    x ^ 2 - y ^ 2 + r * (u * x + v * y) ≤
      leafProfileChord r (u ^ 2) + (1 + r) * ((7 * sqrt 21 - 27) / 36) := by
  obtain ⟨θ, hθ, hθc, hθs⟩ := exists_leaf_quadrant_angle hu hv huv
  obtain ⟨φ, hφ, hφc, hφs⟩ := exists_leaf_quadrant_angle hx hy hxy
  have hcos : cos (θ - φ) = u * x + v * y := by
    rw [cos_sub, hθc, hθs, hφc, hφs]
  have hφ2 : cos (2 * φ) = x ^ 2 - y ^ 2 := by
    rw [cos_two_mul, hφc]
    linarith only [hxy]
  have hθ2 : cos (2 * θ) = 2 * u ^ 2 - 1 := by
    rw [cos_two_mul, hθc]
  by_cases hr4 : r ≤ 4
  · have h := leaf_chord_bound ⟨hr, hr4⟩ hθ hφ
    unfold leafChordExcess at h
    rw [hφ2, hcos, hθc, hθs] at h
    have hh := (div_le_iff₀ (show 0 < 1 + r by positivity)).mp h
    rw [leafProfileChord, if_pos hr4]
    nlinarith only [hh, congrArg (fun z : ℝ => r ^ 2 * z / 8) huv]
  · have h := leaf_chord_bound_large (le_of_lt (lt_of_not_ge hr4)) hθ hφ
    rw [hφ2, hθ2, hcos] at h
    have hh := (div_le_iff₀ (show 0 < 1 + r by positivity)).mp h
    rw [leafProfileChord, if_neg hr4]
    nlinarith only [hh]

theorem exists_leaf_profile_ge_chord {r u v : ℝ} (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = 1 ∧
      leafProfileChord r (u ^ 2) ≤ x ^ 2 - y ^ 2 + r * (u * x + v * y) := by
  by_cases hr4 : r ≤ 4
  · let y := r * v / 4
    let x := sqrt (1 - y ^ 2)
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hyv : y ≤ v := by
      dsimp [y]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr4) hv]
    have hyv2 : y ^ 2 ≤ v ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hyv) (add_nonneg hy hv)]
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith only [huv, hyv2, sq_nonneg u]
    have hsq : x ^ 2 = 1 - y ^ 2 := sq_sqrt hy2
    have hux : u ≤ x := (le_sqrt hu hy2).2 (by linarith only [huv, hyv2])
    have hcross : u ^ 2 ≤ u * x := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hux hu
    refine ⟨x, y, sqrt_nonneg _, hy, by linarith only [hsq], ?_⟩
    rw [leafProfileChord, if_pos hr4]
    calc
      1 + r * u ^ 2 + r ^ 2 * (1 - u ^ 2) / 8 ≤
          1 + r * (u * x) + r ^ 2 * v ^ 2 / 8 := by
        have he : 1 - u ^ 2 = v ^ 2 := by linarith only [huv]
        rw [he]
        linarith only [mul_le_mul_of_nonneg_left hcross hr]
      _ = x ^ 2 - y ^ 2 + r * (u * x + v * y) := by
        dsimp [y] at *
        nlinarith only [hsq]
  · refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [leafProfileChord, if_neg hr4]
    have h : r * (u ^ 2 + v ^ 2) = r := by rw [huv, mul_one]
    nlinarith only [h, huv]

private theorem leaf_profile_chord_zero_lower {r : ℝ} :
    (1 + r) / 2 ≤ leafProfileChord r 0 := by
  unfold leafProfileChord
  split_ifs with hr
  · nlinarith only [sq_nonneg (r - 2)]
  · linarith

private theorem leaf_profile_chord_one (r : ℝ) : leafProfileChord r 1 = 1 + r := by
  unfold leafProfileChord
  split_ifs <;> ring

theorem leaf_profile_chord_scaled {r h h' g : ℝ} (hh : g * h' = h + (g - 1) / 2) :
    g * leafProfileChord r h' = leafProfileChord r h +
      (g - 1) * (leafProfileChord r 0 + leafProfileChord r 1) / 2 := by
  rw [leaf_profile_chord_one]
  unfold leafProfileChord
  split_ifs with hr
  · nlinarith only [congrArg (fun z : ℝ => (r - r ^ 2 / 8) * z) hh]
  · linarith only [hh]

/-- The exact scalar cost of a leaf is absorbed by any scaling at least
\(7\sqrt{21}/27\) when the normalized parent moment has the prescribed
affine relation. -/
theorem leaf_profile_le_scaled_chord {r u v x y h' g : ℝ} (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (huv : u ^ 2 + v ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (hh : g * h' = u ^ 2 + (g - 1) / 2) (hg : 7 * sqrt 21 / 27 ≤ g) :
    x ^ 2 - y ^ 2 + r * (u * x + v * y) ≤ g * leafProfileChord r h' := by
  have hz : (4 : ℝ) < sqrt 21 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hg' : 0 ≤ g - 1 := by linarith
  have hc : (3 / 2 : ℝ) * (1 + r) ≤ leafProfileChord r 0 + leafProfileChord r 1 := by
    rw [leaf_profile_chord_one]
    linarith only [leaf_profile_chord_zero_lower (r := r)]
  have h1 : (7 * sqrt 21 - 27) / 36 ≤ (g - 1) * (3 / 4) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + r by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc hg'
  calc
    _ ≤ leafProfileChord r (u ^ 2) + (1 + r) * ((7 * sqrt 21 - 27) / 36) :=
      leaf_profile_le_chord_add hr hu hv hx hy huv hxy
    _ ≤ leafProfileChord r (u ^ 2) +
        (g - 1) * (leafProfileChord r 0 + leafProfileChord r 1) / 2 := by
      nlinarith only [h2, h3]
    _ = g * leafProfileChord r h' := (leaf_profile_chord_scaled hh).symm

end

end Tridisk

