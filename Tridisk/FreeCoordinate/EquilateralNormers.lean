import Tridisk.Homogeneous.EquilateralScalar

/-! The equality case of the torus discriminant estimate for the
equilateral quadratic. -/

namespace Tridisk.FreeCoordinate

open Complex ComplexConjugate

private noncomputable def contactVertex (a : ℝ) : ℝ :=
  (a+1)*(4-5*a)/(a*(1-a))

private theorem contactVertex_alpha : contactVertex alpha = Real.sqrt 13 - 2 := by
  have ha : 0 < alpha := by linarith only [alpha_bounds.1]
  have h₁ : alpha < 1 := by linarith only [alpha_bounds.2]
  unfold contactVertex
  apply (div_eq_iff (mul_ne_zero ha.ne' (sub_ne_zero.mpr h₁.ne.symm))).2
  unfold alpha
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  linear_combination ((Real.sqrt 13 - 11) / 36) * h

private theorem discriminant_eq_neg_normSq {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    normSq (x + y + z) ^ 2 + 18 * normSq (x + y + z) - 27
        - 8 * ((x + y + z) ^ 3).re =
      -normSq ((x - y) * (x - z) * (y - z)) := by
  let s := x + y + z
  let v := (x - y) * (x - z) * (y - z)
  have hv : conj v = -v := by
    have h := Tridisk.conj_vandermonde hx hy hz hp
    change conj v = -v at h
    exact h
  have hneg : v ^ 2 = -(normSq v : ℂ) := by
    have h := Complex.mul_conj v
    rw [hv] at h
    linear_combination -h
  have hs : conj s = x * y + x * z + y * z := Tridisk.conj_sum_eq_pair_sum hx hy hz hp
  have hd : v ^ 2 = (s * conj s) ^ 2 + 18 * (s * conj s) - 27
      - 4 * (s ^ 3 + conj s ^ 3) := by
    rw [hs]
    dsimp [s, v]
    have h : (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 =
        ((x + y + z) * (x * y + x * z + y * z)) ^ 2
        + 18 * (x + y + z) * (x * y + x * z + y * z) * (x * y * z)
        - 27 * (x * y * z) ^ 2
        - 4 * ((x + y + z) ^ 3 * (x * y * z) + (x * y + x * z + y * z) ^ 3) := by ring
    calc
      _ = (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 := by ring
      _ = _ := by rw [h, hp]; ring
  rw [hneg, Complex.mul_conj, ← map_pow, ← Complex.ofReal_pow] at hd
  have h := congrArg Complex.re hd
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.neg_re,
    Complex.re_ofNat, Complex.mul_re, Complex.conj_re, Complex.ofReal_im,
    Complex.im_ofNat, mul_zero, zero_mul, sub_zero] at h
  change normSq s ^ 2 + 18 * normSq s - 27 - 8 * (s ^ 3).re = -normSq v
  linarith

private theorem equilateral_eq_product_one {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1)
    (h : normSq (Tridisk.symmetricQuadratic (Tridisk.alpha : ℂ) (-1) x y z) =
       (3 * (Tridisk.alpha + 1) / Tridisk.gamma) ^ 2) :
    (x = y ∨ x = z ∨ y = z) ∧ normSq (x + y + z) = Real.sqrt 13 - 2 := by
  let v := (x - y) * (x - z) * (y - z)
  let u := normSq (x + y + z)
  let a := Tridisk.alpha
  have ha : 0 < a := by dsimp [a]; linarith only [Tridisk.alpha_bounds.1]
  have hb : a < 1 := by dsimp [a]; linarith only [Tridisk.alpha_bounds.2]
  have hd := discriminant_eq_neg_normSq hx hy hz hp
  change u ^ 2 + 18 * u - 27 - 8 * ((x + y + z) ^ 3).re = -normSq v at hd
  rw [Tridisk.symmetricQuadratic_of_product_one _ hx hy hz hp,
    Tridisk.symmetricValue_normSq] at h
  change a ^ 2 * u ^ 2 + 4 * (a + 1) ^ 2 * u -
    4 * a * (a + 1) * ((x + y + z) ^ 3).re =
      (3 * (a + 1) / Tridisk.gamma) ^ 2 at h
  have hh : -(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u +
      27 * a * (a + 1) / 2 - (a * (a + 1) / 2) * normSq v =
        (3 * (a + 1) / Tridisk.gamma) ^ 2 := by
    linear_combination h - (a * (a + 1) / 2) * hd
  have ha1 : a + 1 ≠ 0 := by positivity
  have hb1 : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
  have he : Tridisk.symmetricProfile a * (a + 1) ^ 2 -
      (-(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u +
        27 * a * (a + 1) / 2) =
      (a * (1 - a) / 2) * (u - contactVertex a) ^ 2 := by
    unfold Tridisk.symmetricProfile contactVertex
    field_simp [ha.ne', ha1, hb1]
    ring
  have hprofile : Tridisk.symmetricProfile a * (a + 1) ^ 2 =
      (3 * (a + 1) / Tridisk.gamma) ^ 2 := by
    have hs : Tridisk.symmetricProfile a = 9 / Tridisk.gamma ^ 2 :=
      Tridisk.symmetricProfile_alpha
    rw [hs, div_pow]
    ring
  rw [hprofile] at he
  have hsum : (a * (1 - a) / 2) * (u - contactVertex a) ^ 2 +
      (a * (a + 1) / 2) * normSq v = 0 := by linear_combination -he -hh
  have h₁ : 0 < a * (1 - a) / 2 := div_pos (mul_pos ha (sub_pos.mpr hb)) (by norm_num)
  have h₂ : 0 < a * (a + 1) / 2 := by positivity
  have hu0 : (u - contactVertex a) ^ 2 = 0 := by
    have ht : (a * (1 - a) / 2) * (u - contactVertex a) ^ 2 = 0 := by
      linarith only [hsum, mul_nonneg h₁.le (sq_nonneg (u - contactVertex a)),
        mul_nonneg h₂.le (normSq_nonneg v)]
    exact (mul_eq_zero.mp ht).resolve_left h₁.ne'
  have hv0 : normSq v = 0 := by
    have ht : (a * (a + 1) / 2) * normSq v = 0 := by
      simpa [hu0] using hsum
    exact (mul_eq_zero.mp ht).resolve_left h₂.ne'
  have hv' : (x - y) * (x - z) * (y - z) = 0 := by
    change v = 0
    exact Complex.normSq_eq_zero.mp hv0
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp hv' with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl (sub_eq_zero.mp h')
      · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h'))
  · have hu := sub_eq_zero.mp (pow_eq_zero hu0)
    change u = Real.sqrt 13 - 2
    rw [hu]
    exact contactVertex_alpha

/-- Equality in the equilateral scalar bound forces a repeated coordinate
and fixes the squared norm of the sum. -/
theorem equilateral_normers_repeated {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : normSq (Tridisk.symmetricQuadratic (Tridisk.alpha : ℂ) (-1) x y z) =
      (3 * (Tridisk.alpha + 1) / Tridisk.gamma) ^ 2) :
    (x = y ∨ x = z ∨ y = z) ∧ normSq (x + y + z) = Real.sqrt 13 - 2 := by
  obtain ⟨r, hr, hprod⟩ := Tridisk.exists_normalizing_rotation hx hy hz
  have h' : normSq (Tridisk.symmetricQuadratic (Tridisk.alpha : ℂ) (-1)
      (r * x) (r * y) (r * z)) = (3 * (Tridisk.alpha + 1) / Tridisk.gamma) ^ 2 := by
    rw [Tridisk.symmetricQuadratic_rotation, Complex.normSq_mul, ← Complex.sq_norm (r ^ 2),
      norm_pow, hr, one_pow, one_pow, one_mul, h]
  have hzero : r ≠ 0 := by
    intro e
    simp [e] at hr
  obtain ⟨hrepeated, hsum⟩ := equilateral_eq_product_one (by simp [norm_mul, hr, hx])
    (by simp [norm_mul, hr, hy]) (by simp [norm_mul, hr, hz]) hprod h'
  refine ⟨?_, ?_⟩
  · rcases hrepeated with e | e | e
    · exact Or.inl (mul_left_cancel₀ hzero e)
    · exact Or.inr (Or.inl (mul_left_cancel₀ hzero e))
    · exact Or.inr (Or.inr (mul_left_cancel₀ hzero e))
  · rwa [show r * x + r * y + r * z = r * (x + y + z) by ring,
      Complex.normSq_mul, ← Complex.sq_norm r, hr, one_pow, one_mul] at hsum

end Tridisk.FreeCoordinate
