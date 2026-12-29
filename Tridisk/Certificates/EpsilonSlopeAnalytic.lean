import Tridisk.Homogeneous.TriangleProbeBounds

/-! At x=0 the scalar probe simplifies to a rational function with
positive slope. A quartic numerator gives a direct exact certificate
for this derivative range. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

open Set Filter
open scoped Topology

set_option maxHeartbeats 1000000

private noncomputable def K : ℝ := probeK
private noncomputable def L : ℝ := Real.sqrt (2*K-K^2)
private noncomputable def C : ℝ := 2*L/(1+4*K)
private noncomputable def m (e : ℝ) : ℝ := (1-e)/3
private noncomputable def d (e : ℝ) : ℝ := 1/3+e/32
private noncomputable def R (e : ℝ) : ℝ := 1 - m e ^ 2
private noncomputable def U (e : ℝ) : ℝ := d e + m e ^ 2

private noncomputable def P (e : ℝ) : ℝ :=
  C * (1+d e) * (1+K) - 2*K * (d e - m e^2)

private noncomputable def N (e : ℝ) : ℝ :=
  2*K*(U e)^2 - 3*C*K*(1+d e)*U e

private noncomputable def Rd (e : ℝ) : ℝ := 2*m e/3
private noncomputable def Ud (e : ℝ) : ℝ := 1/32-2*m e/3

private noncomputable def Pd (e : ℝ) : ℝ :=
  C/32*(1+K) - 2*K*(1/32+2*m e/3)

private noncomputable def Nd (e : ℝ) : ℝ :=
  4*K*U e*Ud e - 3*C*K*(U e/32+(1+d e)*Ud e)

private theorem K_bounds : 1513878/10000000 ≤ K ∧ K ≤ 1513879/10000000 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have h₁ : (3.6055512 : ℝ) ≤ Real.sqrt 13 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [hr]; norm_num)
  have h₂ : Real.sqrt 13 ≤ (3.6055516 : ℝ) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [hr]; norm_num)
  unfold K probeK
  constructor <;> linarith

private theorem L_bounds : 529015/1000000 ≤ L ∧ L ≤ 529016/1000000 := by
  have h₁ := K_bounds.1
  have h₂ := K_bounds.2
  have hpos : 0 ≤ 2*K-K^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ 2-K by linarith)]
  unfold L
  constructor
  · rw [Real.le_sqrt (by norm_num) hpos]
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ 2-K-1513878/10000000 by linarith)]
  · rw [Real.sqrt_le_left (by norm_num)]
    nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h₂)
      (show 0 ≤ 2-K-1513879/10000000 by linarith)]

private theorem C_bounds : 658981/1000000 ≤ C ∧ C ≤ 658985/1000000 := by
  have hk : 0 < 1+4*K := by linarith [K_bounds.1]
  unfold C
  constructor
  · rw [le_div_iff₀ hk]
    linarith only [L_bounds.1,K_bounds.2]
  · rw [div_le_iff₀ hk]
    linarith only [L_bounds.2,K_bounds.1]

private theorem m_pos {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 1) : 0 < m e := by
  dsimp [m]; linarith [he.2]

private theorem R_pos {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 1) : 0 < R e := by
  have hm : 0 < m e := m_pos he
  have hm' : m e < 1 := by dsimp [m]; linarith [he.1]
  dsimp [R]
  nlinarith only [mul_pos (sub_pos.mpr hm') (show 0 < 1+m e by linarith)]

private theorem compact_formula {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 1) :
    probeG 0 e = P e + N e/R e := by
  have hm := m_pos he
  have hR := R_pos he
  have hK : 1+4*K ≠ 0 := by linarith [K_bounds.1]
  unfold probeG
  simp only [mul_zero,sub_zero,add_zero]
  have hd : probeMass 0 e = d e := by simp [probeMass,d]
  rw [hd]
  change probeF (m e) (m e) (d e) = _
  unfold probeF
  dsimp only
  rw [← pow_two (m e)]
  change 2*L*(m e + m e*d e) *
      (m e+m e*K-(U e/R e)*K*(m e+2*m e))/(m e^2+2*m e*m e*K+2*m e^2*K) -
      2*K*(d e-m e^2-U e^2/R e) = _
  rw [show m e^2+2*m e*m e*K+2*m e^2*K = (1+4*K)*m e^2 by ring]
  unfold P N C U
  field_simp [hm.ne',hR.ne',hK]
  ring

private theorem m_deriv (e : ℝ) : HasDerivAt m (-1/3) e := by
  simpa [m, div_eq_mul_inv, mul_comm] using
    (((hasDerivAt_const e (1:ℝ)).sub (hasDerivAt_id e)).const_mul ((3:ℝ)⁻¹))

private theorem d_deriv (e : ℝ) : HasDerivAt d (1/32) e := by
  convert ((hasDerivAt_const e (1/3:ℝ)).add ((hasDerivAt_id e).const_mul (1/32:ℝ))) using 1
  · funext x
    dsimp [d]
    ring
  · ring

private theorem R_deriv (e : ℝ) : HasDerivAt R (Rd e) e := by
  convert (hasDerivAt_const e (1:ℝ)).sub ((m_deriv e).pow 2) using 1 <;> simp [R,Rd] <;> ring

private theorem U_deriv (e : ℝ) : HasDerivAt U (Ud e) e := by
  convert (d_deriv e).add ((m_deriv e).pow 2) using 1 <;> simp [U,Ud] <;> ring

private theorem P_deriv (e : ℝ) : HasDerivAt P (Pd e) e := by
  convert ((((hasDerivAt_const e (1:ℝ)).add (d_deriv e)).const_mul C).mul_const (1+K)).sub
    (((d_deriv e).sub ((m_deriv e).pow 2)).const_mul (2*K)) using 1 <;> simp [P,Pd] <;> ring

private theorem N_deriv (e : ℝ) : HasDerivAt N (Nd e) e := by
  convert (((U_deriv e).pow 2).const_mul (2*K)).sub
    ((((hasDerivAt_const e (1:ℝ)).add (d_deriv e)).mul (U_deriv e)).const_mul (3*C*K))
    using 1
  · funext x
    dsimp only [N]
    ring
  · dsimp only [Nd]
    ring

private noncomputable def c₀ : ℝ := 86*C*K/81+2*C/81-64*K/81-8/3375
private noncomputable def c₁ : ℝ := -5915*C*K/5184+C/81+1865*K/2592-4/3375
private noncomputable def c₂ : ℝ := -649*C*K/13824-C/216+323*K/6912+1/2250
private noncomputable def c₃ : ℝ := -C*K/162-C/648+K/108+1/6750
private noncomputable def c₄ : ℝ := C*K/648+C/2592-K/432-1/27000

private theorem coefficients_bounds :
    1/10000 ≤ c₀ ∧ 0 ≤ c₁ ∧ -1/1000 ≤ c₂ ∧ -1/1000 ≤ c₃ ∧ 0 ≤ c₄ := by
  have hK0 : 0 ≤ K := by linarith [K_bounds.1]
  have hC0 : 0 ≤ C := by linarith [C_bounds.1]
  have hlo := mul_le_mul C_bounds.1 K_bounds.1 (by norm_num) hC0
  have hhi := mul_le_mul C_bounds.2 K_bounds.2 hK0 (by norm_num)
  constructor
  · unfold c₀; linarith only [hlo,C_bounds.1,K_bounds.2]
  constructor
  · unfold c₁; linarith only [hhi,C_bounds.1,K_bounds.1]
  constructor
  · unfold c₂; linarith only [hhi,C_bounds.2,K_bounds.1]
  constructor
  · unfold c₃; linarith only [hhi,C_bounds.2,K_bounds.1]
  · unfold c₄; linarith only [hlo,C_bounds.1,K_bounds.2]

private theorem slope_numerator_pos {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 71/2000) :
    0 < c₀+c₁*e+c₂*e^2+c₃*e^3+c₄*e^4 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := coefficients_bounds
  have hc₁ := mul_nonneg h₁ he
  have hc₂ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg e)
  have hc₃ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg he 3)
  have hc₄ := mul_nonneg h₄ (pow_nonneg he 4)
  have he2 := pow_le_pow_left₀ he he' 2
  have he3 := pow_le_pow_left₀ he he' 3
  nlinarith only [h₀,hc₁,hc₂,hc₃,hc₄,he2,he3]

/-- The stated slope inequality holds on a slightly larger interval than
the exact rational input box. -/
theorem probeGJet_epsilon_analytic {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 71/2000) :
    3/1000 < (probeGJet 0 e).dy := by
  have heo : e ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hR := R_pos heo
  have hfixed : HasDerivAt (fun t => P t + N t/R t)
      (Pd e+(Nd e * R e-N e * Rd e)/(R e)^2) e :=
    (P_deriv e).add ((N_deriv e).div (R_deriv e) hR.ne')
  have hlocal : (fun t : ℝ => probeG 0 t) =ᶠ[𝓝 e] (fun t => P t + N t/R t) := by
    filter_upwards [Ioo_mem_nhds heo.1 heo.2] with _ ht
    exact compact_formula ht
  have hD := (hfixed.congr_of_eventuallyEq hlocal).deriv
  have hg : goodG 0 e := ⟨⟨by norm_num, by norm_num⟩,⟨by linarith,by linarith⟩⟩
  rw [(hasDerivAt_probeG_ε hg).deriv] at hD
  rw [hD]
  refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (R e))
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  have hnum : Pd e*(R e)^2+ (Nd e * R e-N e * Rd e) - 3/1000*(R e)^2 =
    c₀+c₁*e+c₂*e^2+c₃*e^3+c₄*e^4 := by
    unfold Pd R Nd N Rd U Ud m d c₀ c₁ c₂ c₃ c₄
    ring
  exact sub_pos.mp (hnum.symm ▸ slope_numerator_pos he (by linarith))

/-- The original epsilon-slope range, discharged by the analytic proof
rather than by an interval subdivision. -/
theorem epsilonSlope_analytic_bounds : TriangleTestBounds .epsilonSlope := by
  intro z hz
  have hscale : scale = 35184372088832 := by decide +kernel
  have hl0 : (initialBox .epsilonSlope 0).lower = 0 := by decide +kernel
  have hu0 : (initialBox .epsilonSlope 0).upper = 0 := by decide +kernel
  have hl1 : (initialBox .epsilonSlope 1).lower = 0 := by decide +kernel
  have hu1 : (initialBox .epsilonSlope 1).upper = 1231453023110 := by decide +kernel
  have h0 : 0 ≤ (35184372088832 : ℝ)*z 0 ∧
      (35184372088832 : ℝ)*z 0 ≤ 0 := by
    simpa only [Interval.Encloses,hl0,hu0,hscale,Int.cast_zero,Int.cast_ofNat] using hz 0
  have he : 0 ≤ (35184372088832 : ℝ)*z 1 ∧
      (35184372088832 : ℝ)*z 1 ≤ 1231453023110 := by
    simpa only [Interval.Encloses,hl1,hu1,hscale,Int.cast_zero,Int.cast_ofNat] using hz 1
  have hx : z 0 = 0 := by linarith [h0.1,h0.2]
  have hh : 0 ≤ z 1 := by linarith [he.1]
  have hh' : z 1 ≤ 71/2000 := by linarith [he.2]
  change 3/1000 < (probeGJet (z 0) (z 1)).dy
  rw [hx]
  exact probeGJet_epsilon_analytic hh hh'

end Tridisk.Certificates.TriangleDerivativeChecks
