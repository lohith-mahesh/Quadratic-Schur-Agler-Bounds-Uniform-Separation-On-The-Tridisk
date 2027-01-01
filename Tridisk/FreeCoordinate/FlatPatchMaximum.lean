import Tridisk.FreeCoordinate.FlatPatchData
import Tridisk.FreeCoordinate.FlatPatchCayley

/-! Strict local maximality of the even flat witness in the real three-torus
chart. This theorem does not certify any behavior outside the patch. -/

namespace Tridisk.FreeCoordinate

private theorem flat_lower_of_mass (ts : List FlatTerm) (x y t B C : ℝ)
    (hB : 0 ≤ B) (hC : (flatTermsMass ts : ℝ) ≤ C)
    (h : ∀ e ∈ ts, |e.monomial x y t| ≤ B) :
    -C * B ≤ flatTermsEval ts x y t :=
  (mul_le_mul_of_nonneg_right (neg_le_neg hC) hB).trans (flatTermsEval_lower ts x y t B h)

theorem flatRawDefect_shifted_pos (x y t : ℝ)
    (hx : |x| ≤ 2/25) (hy : |y| ≤ 2/25) (ht : |t| ≤ 2/25)
    (hzero : ¬(x=0 ∧ y=0 ∧ t=0)) :
    0 < flatRawDefect (x+(nullTransverse flatParameter 0 : ℝ)*t)
      (y+(nullTransverse flatParameter 1 : ℝ)*t) t := by
  let r : ℝ := 2/25
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have h1 : -(2559410 : ℝ) * (Real.sqrt (x^2+y^2) * t^2 * r^1) ≤
        flatTermsEval flatQuarticLinear x y t :=
    flat_lower_of_mass flatQuarticLinear x y t _ 2559410 (by positivity)
      (by exact_mod_cast flatQuarticLinear_mass)
      fun e he => flatTerm_bound_1 r x y t e 1 ht hr1
        (flatQuarticLinear_degrees e he).1 (flatQuarticLinear_degrees e he).2
  have h2 : -(24269391 : ℝ) * ((x^2+y^2) * r^2) ≤
        flatTermsEval flatQuarticTransverse x y t :=
    flat_lower_of_mass flatQuarticTransverse x y t _ 24269391 (by positivity)
      (by exact_mod_cast flatQuarticTransverse_mass)
      fun e he => flatTerm_bound_2 r x y t e 2 hx hy ht hr1
        (flatQuarticTransverse_degrees e he).1 (flatQuarticTransverse_degrees e he).2
  have h3 : -(495450 : ℝ) * (t^4*r^2) ≤ flatTermsEval flatHigherPure x y t :=
    flat_lower_of_mass flatHigherPure x y t _ 495450 (by positivity)
      (by exact_mod_cast flatHigherPure_mass)
      fun e he => flatTerm_bound_0 r x y t e ht hr1
        (flatHigherPure_degrees e he).1 (flatHigherPure_degrees e he).2
  have h4 : -(3772196 : ℝ) * (Real.sqrt (x^2+y^2) * t^2 * r^3) ≤
        flatTermsEval flatHigherLinear x y t :=
    flat_lower_of_mass flatHigherLinear x y t _ 3772196 (by positivity)
      (by exact_mod_cast flatHigherLinear_mass)
      fun e he => flatTerm_bound_1 r x y t e 3 ht hr1
        (flatHigherLinear_degrees e he).1 (flatHigherLinear_degrees e he).2
  have h5 : -(132332938 : ℝ) * ((x^2+y^2) * r^4) ≤
        flatTermsEval flatHigherTransverse x y t :=
    flat_lower_of_mass flatHigherTransverse x y t _ 132332938 (by positivity)
      (by exact_mod_cast flatHigherTransverse_mass)
      fun e he => flatTerm_bound_2 r x y t e 4 hx hy ht hr1
        (flatHigherTransverse_degrees e he).1 (flatHigherTransverse_degrees e he).2
  let α := 250000 - 24269391*r^2 - 132332938*r^4
  let β := 231756 - 495450*r^2
  let κ := r * (2559410 + 3772196*r^2)
  refine flat_defect_pos α β κ x y t _ (by norm_num [α,r]) (by norm_num [β,r])
    (by norm_num [κ,α,β,r]) hzero ?_
  rw [flatRawDefect_shifted]
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (flatQuadraticPart_lower x y) (flatPureQuartic_lower t)) h1) h2) h3) h4) h5
  refine le_trans ?_ h
  unfold α β κ
  ring_nf; exact le_rfl

/-- The local bound on the larger box in the shifted transverse coordinates. -/
theorem flatPatch_local_maximum_of_shift (x y t : ℝ)
    (hx : |x - (nullTransverse flatParameter 0 : ℝ) * t| ≤ 2/25)
    (hy : |y - (nullTransverse flatParameter 1 : ℝ) * t| ≤ 2/25)
    (ht : |t| ≤ 2/25) :
    ‖flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t)‖ ≤
      978 + (flatParameter : ℝ) := by
  let a : ℝ := nullTransverse flatParameter 0
  let b : ℝ := nullTransverse flatParameter 1
  let u := x - a*t
  let v := y - b*t
  have hu : |u| ≤ 2/25 := hx
  have hv : |v| ≤ 2/25 := hy
  by_cases hzero : u=0 ∧ v=0 ∧ t=0
  · obtain ⟨hu0,hv0,ht0⟩ := hzero
    have hx0 : x=0 := by simpa [u,ht0] using hu0
    have hy0 : y=0 := by simpa [v,ht0] using hv0
    subst x y t
    have h : flatSignedValue (flatCayley 0) (flatCayley 0) (flatCayley 0) =
        ((978+(flatParameter : ℝ) : ℝ):ℂ) := by
      simp [flatSignedValue,flatCayley,flatUpper,flatLower]
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num [flatParameter])]
  have hp := flatRawDefect_shifted_pos u v t hu hv ht hzero
  rw [show u+(nullTransverse flatParameter 0 : ℝ)*t = x by unfold u a; ring,
      show v+(nullTransverse flatParameter 1 : ℝ)*t = y by unfold v b; ring,
      flatRawDefect_eq_normSq] at hp
  have hval := pos_of_mul_pos_left hp (by positivity :
    0 ≤ (1+x^2)^2 * (1+y^2)^2 * (1+t^2)^2)
  rw [← Complex.norm_mul_self_eq_normSq] at hval
  have hc : (0:ℝ) ≤ 978+(flatParameter : ℝ) := by norm_num [flatParameter]
  nlinarith only [hval,hc,norm_nonneg (flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t))]

theorem flatPatch_local_maximum (x y t : ℝ)
    (hx : |x| ≤ 45/1000) (hy : |y| ≤ 45/1000) (ht : |t| ≤ 45/1000) :
    ‖flatSignedValue (flatCayley x) (flatCayley y) (flatCayley t)‖ ≤
      978 + (flatParameter : ℝ) := by
  let a : ℝ := nullTransverse flatParameter 0
  let b : ℝ := nullTransverse flatParameter 1
  let u := x - a*t
  let v := y - b*t
  have bound_a : |a| ≤ 7/10 := by
    have hc : (↑|nullTransverse flatParameter 0| : ℝ) ≤ ((7/10 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (by decide +kernel)
    simpa only [a,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using hc
  have bound_b : |b| ≤ 7/10 := by
    have hc : (↑|nullTransverse flatParameter 1| : ℝ) ≤ ((7/10 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (by decide +kernel)
    simpa only [b,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using hc
  have hu : |u| ≤ 2/25 := calc
    _ ≤ |x| + |a*t| := abs_sub _ _
    _ = |x| + |a| * |t| := by rw [abs_mul]
    _ ≤ 45/1000 + (7/10)*(45/1000) :=
      add_le_add hx (mul_le_mul bound_a ht (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num
  have hv : |v| ≤ 2/25 := calc
    _ ≤ |y| + |b*t| := abs_sub _ _
    _ = |y| + |b| * |t| := by rw [abs_mul]
    _ ≤ 45/1000 + (7/10)*(45/1000) :=
      add_le_add hy (mul_le_mul bound_b ht (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num
  have htt : |t| ≤ 2/25 := ht.trans (by norm_num)
  exact flatPatch_local_maximum_of_shift x y t hu hv htt

end Tridisk.FreeCoordinate
