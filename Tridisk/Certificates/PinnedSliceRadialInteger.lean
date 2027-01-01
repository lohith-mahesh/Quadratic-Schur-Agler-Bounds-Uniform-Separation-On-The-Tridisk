import Tridisk.Certificates.PinnedSliceRadialBernstein

/-! Fraction-free evaluation of the interval-shift and Bernstein matrices.
Rational arithmetic is needed only once, to form the seven power
coefficients. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree
open scoped BigOperators

private abbrev IntLine := Fin 7 → ℤ

private def commonDen (p : RadialLine) : ℤ := ∏ i, ((p i).den : ℤ)

private def integerLine (p : RadialLine) (D : ℤ) : IntLine :=
  fun i => (p i).num * (D / ((p i).den : ℤ))

private theorem commonDen_pos (p : RadialLine) : 0 < commonDen p := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast (p i).den_pos

private theorem integerLine_cast (p : RadialLine) (i : Fin 7) :
    (integerLine p (commonDen p) i : ℝ) = (commonDen p : ℝ) * (p i : ℝ) := by
  unfold integerLine
  rw [Int.cast_mul,Rat.cast_def]
  have hd : 0 < ((p i).den : ℝ) := by exact_mod_cast (p i).den_pos
  have hdiv : ((p i).den : ℤ) ∣ commonDen p :=
    Finset.dvd_prod_of_mem (fun j => ((p j).den : ℤ)) (Finset.mem_univ i)
  have hM := Int.ediv_mul_cancel hdiv
  have hEq : ((commonDen p / ((p i).den : ℤ) : ℤ) : ℝ)*((p i).den : ℝ) =
      (commonDen p : ℝ) := by exact_mod_cast hM
  apply mul_right_cancel₀ hd.ne'
  calc
    _ = (p i).num * (((commonDen p / ((p i).den : ℤ) : ℤ) : ℝ)*((p i).den : ℝ)) := by ring
    _ = _ := by rw [hEq]; field_simp [hd.ne']; ring

private def iterShiftI (p : IntLine) (L U R : ℤ) : IntLine :=
  fun j => (U-L)^j.val * ∑ k, p k * (Nat.choose k.val j.val : ℤ) * L^(k.val-j.val) * R^(6-k.val)

private def iterBernsteinI (p : IntLine) : IntLine :=
  fun j => ∑ k, p k * ((60 / Nat.choose 6 k.val : ℕ) : ℤ) * (Nat.choose j.val k.val : ℤ)

private noncomputable def linValue (p : IntLine) (x : ℝ) : ℝ := ∑ i, (p i : ℝ) * x^i.val

private noncomputable def bernsteinLinValue (p : IntLine) (x : ℝ) : ℝ :=
  ∑ i, (p i : ℝ) * (Nat.choose 6 i.val : ℝ)*x^i.val*(1-x)^(6-i.val)

private theorem bernsteinLinValue_I (p : IntLine) (x : ℝ) :
    bernsteinLinValue (iterBernsteinI p) x = 60*linValue p x := by
  simp [bernsteinLinValue,iterBernsteinI,linValue,Fin.sum_univ_succ,Nat.choose]
  ring

private theorem linValue_shift_I (p : IntLine) (L U R : ℤ) (l r x : ℝ)
    (hL : (L : ℝ) = (R : ℝ)*l) (hU : (U : ℝ) = (R : ℝ)*r) :
    linValue (iterShiftI p L U R) x = (R : ℝ)^6*linValue p (l+(r-l)*x) := by
  simp [linValue,iterShiftI,Fin.sum_univ_succ,Nat.choose,hL,hU]
  ring

private theorem linValue_integerLine (p : RadialLine) (x : ℝ) :
    linValue (integerLine p (commonDen p)) x = (commonDen p : ℝ)*∑ i,(p i : ℝ)*x^i.val := by
  simp only [linValue,integerLine_cast,Finset.mul_sum,mul_assoc]

private theorem power_radial_eval (a g β h : ℚ) (x : ℝ) :
    (∑ i, ((pinnedSliceRadialCapCoefficients a g β h) i : ℝ)*x^i.val) =
      pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) (h : ℝ) x := by
  simp only [pinnedSliceRadialCapCoefficients,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,
    pinnedSliceRadialCapPolynomial,pinnedSliceRadialCapL,Fin.val_succ,Fin.val_zero]
  ring

private def fastRadialCoeffs (a g β h lo hi : ℚ) : IntLine :=
  let p := pinnedSliceRadialCapCoefficients a g β h
  let L := lo.num * (hi.den : ℤ)
  let U := hi.num * (lo.den : ℤ)
  let R := (lo.den : ℤ) * (hi.den : ℤ)
  iterBernsteinI (iterShiftI (integerLine p (commonDen p)) L U R)

/-- Fraction-free checker for one exact Bernstein interval. -/
def pinnedSliceRadialCheckFast (a g β h lo hi : ℚ) : Bool :=
  let coeffs := fastRadialCoeffs a g β h lo hi
  (List.finRange 7).all fun i => decide (0 ≤ coeffs i)

/-- The integer check proves the same polynomial bound on the entire real
interval. All denominator factors removed before checking are positive. -/
theorem pinnedSliceRadialCheckFast_sound (a g β h lo hi : ℚ) (x : ℝ)
    (hcheck : pinnedSliceRadialCheckFast a g β h lo hi = true)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) (hlt : lo < hi) :
    0 ≤ pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) (h : ℝ) x := by
  let p := pinnedSliceRadialCapCoefficients a g β h
  let D := commonDen p
  let L := lo.num * (hi.den : ℤ)
  let U := hi.num * (lo.den : ℤ)
  let R := (lo.den : ℤ) * (hi.den : ℤ)
  have hdenL : 0 < (lo.den : ℝ) := by exact_mod_cast lo.den_pos
  have hdenU : 0 < (hi.den : ℝ) := by exact_mod_cast hi.den_pos
  have hR : 0 < (R : ℝ) := by simp [R]; positivity
  have hD : 0 < (D : ℝ) := by exact_mod_cast commonDen_pos p
  have hL : (L : ℝ) = (R : ℝ)*(lo : ℝ) := by
    simp only [L,R,Int.cast_mul,Int.cast_natCast,Rat.cast_def]
    field_simp [hdenL.ne']
    <;> ring
  have hU : (U : ℝ) = (R : ℝ)*(hi : ℝ) := by
    simp only [U,R,Int.cast_mul,Int.cast_natCast,Rat.cast_def]
    field_simp [hdenU.ne']
    <;> ring
  have hp : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  have hδ : 0 < (hi : ℝ)-(lo : ℝ) := sub_pos.mpr hp
  let y := (x-(lo : ℝ))/((hi : ℝ)-(lo : ℝ))
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) hδ.le
  have hy' : y ≤ 1 := (div_le_one hδ).2 (sub_le_sub_right hhi _)
  have hre : (lo : ℝ)+((hi : ℝ)-(lo : ℝ))*y = x := by
    dsimp [y]
    field_simp [hδ.ne']
  let B := iterBernsteinI (iterShiftI (integerLine p D) L U R)
  change (List.finRange 7).all (fun i => decide (0 ≤ B i)) = true at hcheck
  have hB (i : Fin 7) : 0 ≤ (B i : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hcheck i (List.mem_finRange i))
  have hv : 0 ≤ bernsteinLinValue B y := by
    apply Finset.sum_nonneg
    intro i _
    have hi := hB i
    have hy'' : 0 ≤ 1-y := sub_nonneg.mpr hy'
    positivity
  dsimp only [B] at hv
  rw [bernsteinLinValue_I,linValue_shift_I _ _ _ _ _ _ _ hL hU,hre,
    linValue_integerLine,power_radial_eval] at hv
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hv (by norm_num : (0:ℝ) < 60)) (by positivity)) hD

/-- Fraction-free version of the no-gap cover checker. -/
def pinnedSliceRadialCoverFast (a g β : ℚ) (lo hi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (hi ≤ lo)
  | (upper,h) :: rest =>
      (decide (lo < upper ∧ 0 ≤ h ∧ h < 1) &&
        pinnedSliceRadialCheckFast a g β h lo upper) &&
      pinnedSliceRadialCoverFast a g β upper hi rest

/-- The integer cover yields a squared interpolation cap everywhere in
its interval, with no gaps between consecutive pieces. -/
theorem pinnedSliceRadialCoverFast_sound (a g β : ℚ) (lo hi : ℚ) (pieces : List (ℚ × ℚ))
    (hc : pinnedSliceRadialCoverFast a g β lo hi pieces = true) (x : ℝ)
    (hl : (lo : ℝ) < x) (hu : x ≤ (hi : ℝ)) :
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧
      0 ≤ pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) h x := by
  induction pieces generalizing lo with
  | nil =>
    have hc' : hi ≤ lo := of_decide_eq_true hc
    exact (not_lt_of_ge (hu.trans (by exact_mod_cast hc'))) hl |>.elim
  | cons row rest ih =>
    obtain ⟨upper,h⟩ := row
    simp only [pinnedSliceRadialCoverFast,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hlu,hh,hh'⟩,hpoly⟩,hr⟩
    by_cases hxu : x ≤ (upper : ℝ)
    · exact ⟨h,by exact_mod_cast hh,by exact_mod_cast hh',
        pinnedSliceRadialCheckFast_sound a g β h lo upper x hpoly hl.le hxu hlu⟩
    · exact ih upper hr (lt_of_not_ge hxu)

end Tridisk.Certificates
