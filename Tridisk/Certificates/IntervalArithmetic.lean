import Tridisk.Certificates.DyadicIntervals
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Outward rounding of the fixed-scale integer operations, interpreted on
real arguments rather than only on rational samples. -/

namespace Tridisk.Certificates.Interval

/-- Closed real enclosure at a common positive integer scale. -/
def Encloses (a : Interval) (s : ℤ) (x : ℝ) : Prop :=
  (a.lower : ℝ) ≤ s * x ∧ s * x ≤ a.upper

private theorem cast_floor_bound (n d : ℤ) (hd : 0 < d) :
    (((n / d : ℤ) : ℝ) * d) ≤ n := by
  exact_mod_cast Int.ediv_mul_le n hd.ne'

/-- Ceiling of an integer quotient with positive denominator. -/
def ceilDiv (n d : ℤ) : ℤ := -((-n) / d)

private theorem cast_ceil_bound (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) ≤ (ceilDiv n d : ℝ) * d := by
  have h := cast_floor_bound (-n) d hd
  push_cast [ceilDiv] at *
  linarith

/-- Rational enclosure at scale `s`; neither endpoint is computed in floating point. -/
def encloseRational (s n d : ℤ) : Interval := ⟨(s * n) / d, ceilDiv (s * n) d⟩

theorem encloses_rational (s n d : ℤ) (hd : 0 < d) :
    (encloseRational s n d).Encloses s ((n : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Encloses, ← mul_div_assoc]
  refine ⟨(le_div_iff₀ hd').mpr ?_, (div_le_iff₀ hd').mpr ?_⟩
  · simpa [encloseRational] using cast_floor_bound (s * n) d hd
  · simpa [encloseRational] using cast_ceil_bound (s * n) d hd

theorem encloses_add {a b : Interval} {s : ℤ} {x y : ℝ}
    (hx : a.Encloses s x) (hy : b.Encloses s y) : (a.add b).Encloses s (x + y) := by
  rcases hx with ⟨hxl, hxu⟩
  rcases hy with ⟨hyl, hyu⟩
  simp only [Encloses, add, Int.cast_add, mul_add]
  exact ⟨add_le_add hxl hyl, add_le_add hxu hyu⟩

theorem encloses_neg {a : Interval} {s : ℤ} {x : ℝ} (hx : a.Encloses s x) :
    a.neg.Encloses s (-x) := by
  rcases hx with ⟨hl, hu⟩
  simp only [Encloses, neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg hu, neg_le_neg hl⟩

theorem encloses_sub {a b : Interval} {s : ℤ} {x y : ℝ}
    (hx : a.Encloses s x) (hy : b.Encloses s y) : (a.sub b).Encloses s (x - y) := by
  simpa only [sub, sub_eq_add_neg] using encloses_add hx (encloses_neg hy)

private theorem le_corner_mul {l u l' u' x y z : ℝ}
    (hx : l ≤ x ∧ x ≤ u) (hy : l' ≤ y ∧ y ≤ u')
    (h₁ : z ≤ l * l') (h₂ : z ≤ l * u') (h₃ : z ≤ u * l') (h₄ : z ≤ u * u') :
    z ≤ x * y := by
  have step {a : ℝ} (hal : z ≤ a * l') (hau : z ≤ a * u') : z ≤ a * y := by
    by_cases h : 0 ≤ a
    · exact hal.trans (mul_le_mul_of_nonneg_left hy.1 h)
    · exact hau.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge h))
  by_cases h : 0 ≤ y
  · exact (step h₁ h₂).trans (mul_le_mul_of_nonneg_right hx.1 h)
  · exact (step h₃ h₄).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge h))

private theorem mul_le_corner {l u l' u' x y z : ℝ}
    (hx : l ≤ x ∧ x ≤ u) (hy : l' ≤ y ∧ y ≤ u')
    (h₁ : l * l' ≤ z) (h₂ : l * u' ≤ z) (h₃ : u * l' ≤ z) (h₄ : u * u' ≤ z) :
    x * y ≤ z := by
  have h := le_corner_mul hx (show -u' ≤ -y ∧ -y ≤ -l' from
    ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩) (z := -z)
    (by simpa [mul_neg] using neg_le_neg h₂)
    (by simpa [mul_neg] using neg_le_neg h₁)
    (by simpa [mul_neg] using neg_le_neg h₄)
    (by simpa [mul_neg] using neg_le_neg h₃)
  simpa using h

/-- Product at scale `s`, computed from the four endpoint products. -/
def mul (s : ℤ) (a b : Interval) : Interval :=
  let ll := a.lower * b.lower
  let lu := a.lower * b.upper
  let ul := a.upper * b.lower
  let uu := a.upper * b.upper
  ⟨min (min ll lu) (min ul uu) / s, ceilDiv (max (max ll lu) (max ul uu)) s⟩

theorem encloses_mul {a b : Interval} {s : ℤ} {x y : ℝ} (hs : 0 < s)
    (hx : a.Encloses s x) (hy : b.Encloses s y) : (mul s a b).Encloses s (x * y) := by
  let l := min (min (a.lower * b.lower) (a.lower * b.upper))
    (min (a.upper * b.lower) (a.upper * b.upper))
  let u := max (max (a.lower * b.lower) (a.lower * b.upper))
    (max (a.upper * b.lower) (a.upper * b.upper))
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hl : (l : ℝ) ≤ ((s : ℝ) * x) * (s * y) := by
    apply le_corner_mul hx hy <;> push_cast [l] <;> simp
  have hu : ((s : ℝ) * x) * (s * y) ≤ (u : ℝ) := by
    apply mul_le_corner hx hy <;> push_cast [u] <;> simp
  change ((l / s : ℤ) : ℝ) ≤ s * (x * y) ∧ s * (x * y) ≤ (ceilDiv u s : ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ hs'
    calc
      ((l / s : ℤ) : ℝ) * s ≤ l := cast_floor_bound l s hs
      _ ≤ (s * (x * y)) * s := by convert hl using 1; ring
  · apply le_of_mul_le_mul_right _ hs'
    calc
      (s * (x * y)) * s ≤ u := by convert hu using 1; ring
      _ ≤ (ceilDiv u s : ℝ) * s := cast_ceil_bound u s hs

/-- Reciprocal on a strictly positive input enclosure at scale `s`. -/
def recip (s : ℤ) (a : Interval) : Interval :=
  ⟨s ^ 2 / a.upper, ceilDiv (s ^ 2) a.lower⟩

theorem encloses_recip {a : Interval} {s : ℤ} {x : ℝ}
    (hs : 0 < s) (ha : 0 < a.lower) (hx : a.Encloses s x) :
    (recip s a).Encloses s x⁻¹ := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ha' : (0 : ℝ) < a.lower := by exact_mod_cast ha
  have hu : (0 : ℝ) < a.upper := ha'.trans_le (hx.1.trans hx.2)
  have hu' : 0 < a.upper := by exact_mod_cast hu
  have h : 0 < (s : ℝ) * x := ha'.trans_le hx.1
  have hxp : 0 < x := pos_of_mul_pos_right h hs'.le
  have hl := cast_floor_bound (s ^ 2) a.upper hu'
  have hh := cast_ceil_bound (s ^ 2) a.lower ha
  push_cast at hl hh
  change (((s ^ 2 / a.upper : ℤ) : ℝ) ≤ (s : ℝ) * x⁻¹) ∧
    (s : ℝ) * x⁻¹ ≤ (ceilDiv (s ^ 2) a.lower : ℝ)
  have h1 : (s : ℝ) ^ 2 / a.upper ≤ s * x⁻¹ := by
    apply (div_le_iff₀ hu).2
    have hmul := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ (s : ℝ) * x⁻¹ by positivity)
    convert hmul using 1
    field_simp [hxp.ne']
    ring
  have h2 : (s : ℝ) * x⁻¹ ≤ (s : ℝ) ^ 2 / a.lower := by
    apply (le_div_iff₀ ha').2
    have hmul := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ (s : ℝ) * x⁻¹ by positivity)
    convert hmul using 1
    field_simp [hxp.ne']
    ring
  exact ⟨((le_div_iff₀ hu).mpr hl).trans h1, h2.trans ((div_le_iff₀ ha').mpr hh)⟩


/-- Squaring with a zero lower endpoint when the input crosses zero. -/
def sq (s : ℤ) (a : Interval) : Interval :=
  let ll := a.lower ^ 2
  let uu := a.upper ^ 2
  let l := if a.lower ≤ 0 ∧ 0 ≤ a.upper then 0 else min ll uu
  ⟨l / s, ceilDiv (max ll uu) s⟩

theorem encloses_sq {a : Interval} {s : ℤ} {x : ℝ} (hs : 0 < s)
    (hx : a.Encloses s x) : (sq s a).Encloses s (x ^ 2) := by
  let l := if a.lower ≤ 0 ∧ 0 ≤ a.upper then (0 : ℤ) else min (a.lower ^ 2) (a.upper ^ 2)
  let u := max (a.lower ^ 2) (a.upper ^ 2)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  let y := (s : ℝ) * x
  have hl : (l : ℝ) ≤ y ^ 2 := by
    by_cases h : a.lower ≤ 0 ∧ 0 ≤ a.upper
    · simp only [l, if_pos h, Int.cast_zero]; positivity
    · simp only [l, if_neg h, Int.cast_min, Int.cast_pow]
      push_neg at h
      by_cases h' : a.lower ≤ 0
      · have hu : (a.upper : ℝ) < 0 := by exact_mod_cast h h'
        have hy : 0 ≤ -y := neg_nonneg.mpr (hx.2.trans hu.le)
        have hu' : 0 ≤ -(a.upper : ℝ) := by linarith
        have hu'' : -(a.upper : ℝ) ≤ -y := neg_le_neg hx.2
        apply (min_le_right _ _).trans
        simpa using (sq_le_sq₀ hu' hy).mpr hu''
      · have hlow : 0 ≤ (a.lower : ℝ) := by exact_mod_cast le_of_lt (lt_of_not_ge h')
        exact (min_le_left _ _).trans ((sq_le_sq₀ hlow (hlow.trans hx.1)).mpr hx.1)
  have hu : y ^ 2 ≤ (u : ℝ) := by
    push_cast [u]
    by_cases hy : 0 ≤ y
    · exact ((sq_le_sq₀ hy (hy.trans hx.2)).mpr hx.2).trans (le_max_right _ _)
    · have hneg : 0 ≤ -y := by linarith [lt_of_not_ge hy]
      have hlow : -y ≤ -(a.lower : ℝ) := neg_le_neg hx.1
      have hsq := (sq_le_sq₀ hneg (hneg.trans hlow)).mpr hlow
      simpa using (show y ^ 2 ≤ (a.lower : ℝ) ^ 2 by simpa using hsq).trans (le_max_left _ _)
  change ((l / s : ℤ) : ℝ) ≤ s * x ^ 2 ∧ s * x ^ 2 ≤ (ceilDiv u s : ℝ)
  have he : ((s : ℝ) * x ^ 2) * s = y ^ 2 := by dsimp [y]; ring
  refine ⟨le_of_mul_le_mul_right ((cast_floor_bound l s hs).trans (he ▸ hl)) hs', ?_⟩
  exact le_of_mul_le_mul_right ((he ▸ hu).trans (cast_ceil_bound u s hs)) hs'

private theorem int_sqrt_bounds {n : ℤ} (hn : 0 ≤ n) :
    Int.sqrt n ^ 2 ≤ n ∧ n < (Int.sqrt n + 1) ^ 2 := by
  have h := Int.toNat_of_nonneg hn
  rw [← h]
  simp only [Int.sqrt_natCast]
  exact ⟨by exact_mod_cast Nat.sqrt_le' n.toNat,
    by exact_mod_cast Nat.lt_succ_sqrt' n.toNat⟩

/-- Rounded-up integer square root, with exact squares kept exact. -/
def ceilSqrt (n : ℤ) : ℤ :=
  let m := Int.sqrt n
  if m ^ 2 = n then m else m + 1

private theorem ceilSqrt_bounds {n : ℤ} (hn : 0 ≤ n) :
    0 ≤ ceilSqrt n ∧ n ≤ ceilSqrt n ^ 2 := by
  by_cases h : Int.sqrt n ^ 2 = n
  · exact ⟨by simpa [ceilSqrt, h] using Int.sqrt_nonneg n, by simp [ceilSqrt, h]⟩
  · simpa only [ceilSqrt, if_neg h] using
      And.intro (by have := Int.sqrt_nonneg n; omega : 0 ≤ Int.sqrt n + 1)
        (int_sqrt_bounds hn).2.le

/-- Square root at scale `s`, for an interval with nonnegative lower endpoint. -/
def sqrt (s : ℤ) (a : Interval) : Interval :=
  ⟨Int.sqrt (s * a.lower), ceilSqrt (s * a.upper)⟩

theorem encloses_sqrt {a : Interval} {s : ℤ} {x : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a.lower) (hx : a.Encloses s x) :
    (sqrt s a).Encloses s (Real.sqrt x) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ha' : 0 ≤ (a.lower : ℝ) := by exact_mod_cast ha
  have hu : 0 ≤ a.upper := ha.trans (by exact_mod_cast hx.1.trans hx.2)
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (ha'.trans hx.1) hs'
  have hl := (int_sqrt_bounds (mul_nonneg hs.le ha)).1
  have hh := ceilSqrt_bounds (mul_nonneg hs.le hu)
  have hE : ((s : ℝ) * Real.sqrt x) ^ 2 = s * (s * x) := by
    rw [mul_pow, Real.sq_sqrt hx0, pow_two, mul_assoc]
  have hln : (0 : ℝ) ≤ (Int.sqrt (s * a.lower) : ℤ) := by
    exact_mod_cast Int.sqrt_nonneg (s * a.lower)
  have hun : (0 : ℝ) ≤ (ceilSqrt (s * a.upper) : ℤ) := by exact_mod_cast hh.1
  change ((Int.sqrt (s * a.lower) : ℤ) : ℝ) ≤ s * Real.sqrt x ∧
    s * Real.sqrt x ≤ ((ceilSqrt (s * a.upper) : ℤ) : ℝ)
  constructor
  · apply (sq_le_sq₀ hln (by positivity)).mp
    rw [hE]
    exact (show (((Int.sqrt (s * a.lower) : ℤ) : ℝ) ^ 2) ≤ s * (a.lower : ℝ) by
      exact_mod_cast hl).trans (mul_le_mul_of_nonneg_left hx.1 hs'.le)
  · apply (sq_le_sq₀ (by positivity) hun).mp
    rw [hE]
    exact (mul_le_mul_of_nonneg_left hx.2 hs'.le).trans
      (show (s : ℝ) * a.upper ≤ (((ceilSqrt (s * a.upper) : ℤ) : ℝ) ^ 2) by
        exact_mod_cast hh.2)

/-- Splitting a real enclosure covers both halves without excluding the cut. -/
theorem encloses_split {a : Interval} {s : ℤ} {x : ℝ} (m : ℤ) (hx : a.Encloses s x) :
    (Interval.mk a.lower m).Encloses s x ∨ (Interval.mk m a.upper).Encloses s x := by
  rcases le_total ((s : ℝ) * x) m with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

end Tridisk.Certificates.Interval
