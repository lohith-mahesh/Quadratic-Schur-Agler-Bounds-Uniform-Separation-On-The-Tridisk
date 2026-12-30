import Tridisk.FreeCoordinate.FlatDefect

/-! Bounds for a polynomial with distinct transverse and null scales. -/

namespace Tridisk.FreeCoordinate

structure FlatTerm where
  coeff : ℚ
  a : ℕ
  b : ℕ
  k : ℕ

noncomputable def FlatTerm.monomial (x y t : ℝ) (e : FlatTerm) : ℝ :=
  x ^ e.a * y ^ e.b * t ^ e.k

noncomputable def flatTermsEval (es : List FlatTerm) (x y t : ℝ) : ℝ :=
  (es.map fun e => (e.coeff : ℝ) * e.monomial x y t).sum

def flatTermsMass (es : List FlatTerm) : ℚ :=
  (es.map fun e => |e.coeff|).sum

theorem flatTermsEval_lower (es : List FlatTerm) (x y t B : ℝ)
    (h : ∀ e ∈ es, |e.monomial x y t| ≤ B) :
    -(flatTermsMass es : ℝ) * B ≤ flatTermsEval es x y t := by
  induction es with
  | nil => simp [flatTermsMass, flatTermsEval]
  | cons e es ih =>
    simp only [flatTermsEval, flatTermsMass, List.map_cons, List.sum_cons, Rat.cast_add,
      Rat.cast_abs, neg_add, add_mul]
    have hbound := mul_le_mul_of_nonneg_left (h e List.mem_cons_self) (abs_nonneg (e.coeff : ℝ))
    have hterm := neg_abs_le ((e.coeff : ℝ) * e.monomial x y t)
    rw [abs_mul] at hterm
    exact add_le_add (le_trans (by simpa only [neg_mul] using neg_le_neg hbound) hterm)
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem flatTerm_bound_0 (r x y t : ℝ) (e : FlatTerm)
    (hr : |t| ≤ r) (hr1 : r ≤ 1) (he : e.a + e.b = 0) (hk : 6 ≤ e.k) :
    |e.monomial x y t| ≤ t ^ 4 * r ^ 2 := by
  obtain ⟨ha, hb⟩ : e.a = 0 ∧ e.b = 0 := by omega
  have hk' : e.k = 4 + (e.k - 4) := by omega
  have h : |t|^(e.k - 4) ≤ r^2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hr _).trans
      (pow_le_pow_of_le_one (by linarith [abs_nonneg t]) hr1 (by omega))
  simp only [FlatTerm.monomial, ha, hb, pow_zero, mul_one, one_mul, abs_pow]
  rw [hk', pow_add, show |t|^4 = t^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem flatTerm_bound_1 (r x y t : ℝ) (e : FlatTerm) (j : ℕ)
    (ht : |t| ≤ r) (hr1 : r ≤ 1) (he : e.a + e.b = 1) (hk : 2+j ≤ e.k) :
    |e.monomial x y t| ≤ Real.sqrt (x^2+y^2) * t^2 * r^j := by
  have hk' : e.k = 2 + (e.k - 2) := by omega
  have hpow : |t|^(e.k - 2) ≤ r^j :=
    (pow_le_pow_left₀ (abs_nonneg _) ht _).trans
      (pow_le_pow_of_le_one (by linarith [abs_nonneg t]) hr1 (by omega))
  simp only [FlatTerm.monomial, abs_mul, abs_pow]
  rw [hk', pow_add, sq_abs, ← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (transverse_linear_bound x y e.a e.b he) (sq_nonneg t))
    hpow (by positivity) (by positivity)

theorem flatTerm_bound_2 (r x y t : ℝ) (e : FlatTerm) (j : ℕ)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (ht : |t| ≤ r) (hr1 : r ≤ 1)
    (he : 2 ≤ e.a + e.b) (hk : j + 2 ≤ e.a + e.b + e.k) :
    |e.monomial x y t| ≤ (x^2+y^2) * r^j := by
  have hr0 := (abs_nonneg x).trans hx
  simp only [FlatTerm.monomial, abs_mul, abs_pow]
  calc
    _ ≤ ((x^2+y^2) * r^(e.a+e.b-2)) * r^e.k :=
      mul_le_mul (transverse_power_bound r x y e.a e.b hx hy he)
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)
    _ = (x^2+y^2)*r^(e.a+e.b-2+e.k) := by rw [pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith [abs_nonneg x]) hr1 (by omega)) (by positivity)

end Tridisk.FreeCoordinate
