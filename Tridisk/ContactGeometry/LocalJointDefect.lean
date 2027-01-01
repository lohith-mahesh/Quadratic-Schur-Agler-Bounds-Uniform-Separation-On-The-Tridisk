import Tridisk.ContactGeometry.LocalScalars

/-! Joint scalar budgets for the quantitative pinned moment estimates. -/

namespace Tridisk.ContactGeometry

theorem local_joint_defect_budget {m Δ P Q E d : ℝ}
    (hm : 7/4 ≤ m) (hm' : 8/15 ≤ 2*m-3)
    (hΔ : 0 ≤ Δ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hE : E ≤ P+2*Q/3)
    (hd : (m/2)*(Δ+P)+((2*m-3)/6)*Q ≤ d) :
    let u := (m/2)*Δ
    let v := d-u
    0 ≤ u ∧ 0 ≤ v ∧ Δ ≤ (8/7)*u ∧ E ≤ (15/2)*v ∧ Q ≤ (45/4)*v := by
  dsimp only
  have hm₀ : 0 ≤ m/2 := by linarith only [hm]
  have hm₁ : 0 ≤ (2*m-3)/6 := by linarith
  have hD := mul_le_mul_of_nonneg_right (show (7/8 : ℝ) ≤ m/2 by linarith) hΔ
  have hP' := mul_le_mul_of_nonneg_right (show (2/15 : ℝ) ≤ m/2 by linarith) hP
  have hQ' := mul_le_mul_of_nonneg_right (show (4/45 : ℝ) ≤ (2*m-3)/6 by linarith) hQ
  have hu := mul_nonneg hm₀ hΔ
  have hrp := mul_nonneg hm₀ hP
  have hrq := mul_nonneg hm₁ hQ
  exact ⟨hu,by linarith only [hd,hrp,hrq],by linarith only [hD],
    by linarith only [hE,hd,hP',hQ'],by linarith only [hd,hrp,hQ']⟩

private theorem sqrt_le_scaled_sqrt {x y c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (h : x ≤ c^2*y) :
    Real.sqrt x ≤ c*Real.sqrt y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hx, mul_pow, Real.sq_sqrt hy]
  exact h

private theorem weighted_two_sqrt {u v a b k : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (h : a^2+b^2 ≤ k^2) :
    a*Real.sqrt u+b*Real.sqrt v ≤ k*Real.sqrt (u+v) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg hu hv)]
  have hs : (a*Real.sqrt u+b*Real.sqrt v)^2 ≤ (a^2+b^2)*(u+v) := by
    have he : (a*Real.sqrt u+b*Real.sqrt v)^2 +
        (b*Real.sqrt u-a*Real.sqrt v)^2 = (a^2+b^2)*(u+v) := by
      calc
        _ = (a^2+b^2)*((Real.sqrt u)^2+(Real.sqrt v)^2) := by ring
        _ = _ := by rw [Real.sq_sqrt hu,Real.sq_sqrt hv]
    linarith only [he,sq_nonneg (b*Real.sqrt u-a*Real.sqrt v)]
  exact hs.trans (mul_le_mul_of_nonneg_right h (add_nonneg hu hv))

/-- The diagonal and linear bounds from the joint energy split. -/
theorem local_joint_diagonal_linear_bounds {u v Δ E Q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hΔ' : Δ ≤ (8/7)*u) (hE' : E ≤ (15/2)*v) (hQ' : Q ≤ (45/4)*v) :
    Real.sqrt E+Real.sqrt Δ ≤ 3*Real.sqrt (u+v) ∧
      (2/3)*(4*Real.sqrt E+8*Real.sqrt Δ+2*Real.sqrt 3*Real.sqrt Q) ≤
        19*Real.sqrt (u+v) := by
  have hΔr : Real.sqrt Δ ≤ (15/14)*Real.sqrt u :=
    sqrt_le_scaled_sqrt hΔ hu (by norm_num)
      (hΔ'.trans (mul_le_mul_of_nonneg_right (by norm_num) hu))
  have hEr : Real.sqrt E ≤ (11/4)*Real.sqrt v :=
    sqrt_le_scaled_sqrt hE hv (by norm_num)
      (hE'.trans (mul_le_mul_of_nonneg_right (by norm_num) hv))
  have hQ3 : Real.sqrt (3*Q) ≤ 6*Real.sqrt v :=
    sqrt_le_scaled_sqrt (by positivity) hv (by norm_num)
      (by linarith only [hQ',hv])
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hQ3
  constructor
  · calc
      _ ≤ (15/14)*Real.sqrt u+(11/4)*Real.sqrt v := by linarith only [hΔr,hEr]
      _ ≤ _ := weighted_two_sqrt hu hv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hS : 9*Real.sqrt u+23*Real.sqrt v ≤ (57/2)*Real.sqrt (u+v) :=
      weighted_two_sqrt hu hv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hΔ'' : Real.sqrt Δ ≤ (9/8)*Real.sqrt u := hΔr.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    linarith only [hS,hΔ'',hEr,hQ3]

/-- The row-sum and real trace/mean-mixed bounds. The variables x and y
are the norms of the two coordinate sums in the pinned corner. -/
theorem local_joint_row_real_bounds {u v Δ E Q x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x^2+y^2 ≤ Q) (hΔ' : Δ ≤ (8/7)*u)
    (hE' : E ≤ (15/2)*v) (hQ' : Q ≤ (45/4)*v) :
    Real.sqrt 3*min x y ≤ (411/100)*Real.sqrt (u+v) ∧
      (Δ+E)/2 ≤ 5*(u+v) ∧ (x*y+(Δ+E)/2)/2 ≤ 6*(u+v) := by
  have hmin : 0 ≤ min x y := le_min hx hy
  have hmx := (sq_le_sq₀ hmin hx).2 (min_le_left x y)
  have hmy := (sq_le_sq₀ hmin hy).2 (min_le_right x y)
  have hd : (Δ+E)/2 ≤ 5*(u+v) := by linarith only [hΔ',hE',hu,hv]
  refine ⟨?_, hd, ?_⟩
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
      Real.sq_sqrt (add_nonneg hu hv)]
    nlinarith only [hmx,hmy,hxy,hQ',hu,hv]
  · nlinarith only [hd,hxy,hQ',hu,hv,sq_nonneg (x-y)]

end Tridisk.ContactGeometry
