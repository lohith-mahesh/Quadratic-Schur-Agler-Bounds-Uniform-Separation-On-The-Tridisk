import Tridisk.FreeCoordinate.EquilateralNormers
import Tridisk.FreeCoordinate.CompactPerturbation
import Tridisk.Foundations.TorusMaximum
import Tridisk.Homogeneous.EquilateralPolynomial

/-! A scalar upper estimate along the perturbation separating the free lift
from the sharp homogeneous ratio. -/

namespace Tridisk.FreeCoordinate

open MvPolynomial ComplexConjugate
open scoped ENNReal

noncomputable def localFreeBaseNorm : ℝ := 3 * (alpha + 1) / gamma

theorem localFreeBaseNorm_pos : 0 < localFreeBaseNorm :=
  div_pos (by linarith only [alpha_bounds.1]) gamma_pos

/-- The quadratic-linear direction used for the local free-coordinate
obstruction. Its square variation is centered. -/
noncomputable def localFreeDirection : Polynomial 3 :=
  X 0 - X 1 + C 4 * (-(X 0)^2 - (X 1)^2 + C 2 * (X 2)^2)

/-- The real affine path from the homogeneous extremizer. -/
noncomputable def localFreePath (t : ℝ) : Polynomial 3 :=
  equilateralPolynomial + C (t : ℂ) * localFreeDirection

private def hval (x y z : ℂ) : ℂ :=
  x - y + 4 * (-x ^ 2 - y ^ 2 + 2 * z ^ 2)

private theorem eval_localFreeDirection (z : Fin 3 → ℂ) :
    eval z localFreeDirection = hval (z 0) (z 1) (z 2) := by
  simp [localFreeDirection, hval]

private noncomputable def qval (x y z : ℂ) : ℂ :=
  symmetricQuadratic (alpha : ℂ) (-1) x y z

private theorem eval_equilateral_qval (z : Fin 3 → ℂ) :
    eval z equilateralPolynomial = qval (z 0) (z 1) (z 2) := by
  rw [equilateralPolynomial, eval_symmetricCoefficients, qval]

private theorem localFreeBaseNorm_bounds : (43 / 10 : ℝ) < localFreeBaseNorm ∧ localFreeBaseNorm < 433 / 100 := by
  unfold localFreeBaseNorm
  constructor
  · apply (lt_div_iff₀ gamma_pos).2
    unfold alpha
    linarith only [sqrtThirteen_bounds.1, gamma_bounds.2]
  · apply (div_lt_iff₀ gamma_pos).2
    unfold alpha
    linarith only [sqrtThirteen_bounds.2, gamma_bounds.1]

private theorem real_repeated_cross (w : ℂ) (hw : ‖w‖ = 1)
    (hwre : w.re = (Real.sqrt 13 - 7) / 4) :
    (conj (qval 1 1 w) * (w^2 - 1)).re = (25 * Real.sqrt 13 - 86) / 6 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  have h₁ : (conj (qval 1 1 w) * (w^2 - 1)).re =
      2 * alpha * w.re^2 - 2 * alpha - 4 * w.re^2 + 4 := by
    simp only [qval, symmetricQuadratic, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, pow_two]
    linear_combination -(alpha * w.re^2 + alpha * w.im^2 - 4 * w.re + 2) * h
  rw [h₁, hwre]
  unfold alpha
  linear_combination ((Real.sqrt 13 - 25) / 48) *
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13))

private theorem singleton_ratio {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hs : Complex.normSq (a + a + b) = Real.sqrt 13 - 2) :
    ∃ w : ℂ, b = a*w ∧ ‖w‖ = 1 ∧ w.re = (Real.sqrt 13 - 7)/4 := by
  let w := b/a
  have ha₀ : a ≠ 0 := by intro e; simp [e] at ha
  have hbw : b = a*w := by dsimp [w]; field_simp
  have hw : ‖w‖ = 1 := by simp [w,norm_div,ha,hb]
  have hsum : a+a+b = a*(2+w) := by rw [hbw]; ring
  rw [hsum, Complex.normSq_mul, ← Complex.sq_norm a, ha, one_pow, one_mul] at hs
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  have hs' : Complex.normSq (2+w) = 5 + 4 * w.re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_add]
    linear_combination -h
  exact ⟨w, hbw, hw, by linarith only [hs,hs']⟩

private theorem multiply_unit_phase {a : ℂ} (ha : ‖a‖ = 1) (q u v : ℂ) :
    conj (a^2 * q) * (a*u + a^2*v) =
      conj q * (conj a * u + v) := by
  have hu : a * conj a = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, ha]; norm_num
  simp only [map_mul, map_pow]
  calc
    _ = (conj a ^ 2 * a) * (conj q * u) + (a * conj a)^2 * (conj q * v) := by ring
    _ = _ := by
      rw [show conj a ^ 2 * a = conj a * (a * conj a) by ring, hu]
      ring

private theorem real_affine_pairing (q u v : ℂ) (c : ℝ) :
    (q*(u+(c:ℂ)*v)).re = (q*u).re + c*(q*v).re := by
  rw [mul_add, Complex.add_re, show q*((c:ℂ)*v) = (c:ℂ)*(q*v) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem cross_at_singleton_bound {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (hre : w.re = (Real.sqrt 13 - 7)/4) (hq : ‖qval 1 1 w‖ = localFreeBaseNorm) :
    (conj (a^2 * qval 1 1 w) *
        (a*(w-1) - 4*a^2*(w^2-1))).re ≤ 4 * localFreeBaseNorm / 3 ∧
    (conj (a^2 * qval 1 1 w) *
        (a*(1-w) - 4*a^2*(w^2-1))).re ≤ 4 * localFreeBaseNorm / 3 ∧
    (conj (a^2 * qval 1 1 w) * (8*a^2*(w^2-1))).re ≤ 4 * localFreeBaseNorm / 3 := by
  have hr := real_repeated_cross w hw hre
  have hlow : 3 * localFreeBaseNorm / 20 ≤ (25 * Real.sqrt 13 - 86) / 6 := by
    linarith only [sqrtThirteen_bounds.1,localFreeBaseNorm_bounds.2]
  have hhigh : (25 * Real.sqrt 13 - 86)/6 ≤ localFreeBaseNorm/6 := by
    linarith only [sqrtThirteen_bounds.2,localFreeBaseNorm_bounds.1]
  have hdist : ‖w - 1‖ ≤ (193/100 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero]
    nlinarith only [hre, h, sqrtThirteen_bounds.1]
  have hlinear (z : ℂ) (hz : ‖z‖ ≤ (193/100 : ℝ)) :
      (conj (qval 1 1 w) * (conj a * z)).re ≤ (193/100) * localFreeBaseNorm := by
    refine (Complex.re_le_norm _).trans ?_
    simp only [norm_mul, Complex.norm_conj, hq, ha, one_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hz localFreeBaseNorm_pos.le
  constructor
  · rw [show a*(w-1) - 4*a^2*(w^2-1) = a*(w-1) + a^2*(((-4:ℝ):ℂ)*(w^2-1)) by
        push_cast; ring,
      multiply_unit_phase ha, real_affine_pairing, hr]
    linarith only [hlinear (w-1) hdist, hlow, localFreeBaseNorm_pos]
  constructor
  · have hdist' : ‖1-w‖ ≤ (193/100 : ℝ) := by rwa [norm_sub_rev]
    rw [show a*(1-w) - 4*a^2*(w^2-1) = a*(1-w) + a^2*(((-4:ℝ):ℂ)*(w^2-1)) by
        push_cast; ring,
      multiply_unit_phase ha, real_affine_pairing, hr]
    linarith only [hlinear (1-w) hdist', hlow, localFreeBaseNorm_pos]
  · rw [show 8*a^2*(w^2-1) = a*0 + a^2*(((8:ℝ):ℂ)*(w^2-1)) by
        push_cast; ring,
      multiply_unit_phase ha, mul_zero, real_affine_pairing, mul_zero, Complex.zero_re, hr]
    linarith only [hhigh]

private theorem cross_at_equilateral_normer {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hq : ‖qval x y z‖ = localFreeBaseNorm) :
    (conj (qval x y z) * hval x y z).re ≤ 4*localFreeBaseNorm/3 := by
  have hq' := Complex.sq_norm (qval x y z)
  rw [hq] at hq'
  obtain ⟨hrepeated, hsum⟩ :=
    equilateral_normers_repeated hx hy hz hq'.symm
  rcases hrepeated with e | e | e
  · subst y
    obtain ⟨w, rfl, hw, hwre⟩ := singleton_ratio hx hz hsum
    rw [show qval x x (x*w) = x^2*qval 1 1 w by simp only [qval,symmetricQuadratic]; ring] at hq ⊢
    rw [norm_mul, norm_pow, hx, one_pow, one_mul] at hq
    rw [show hval x x (x*w) = 8*x^2*(w^2-1) by simp only [hval]; ring]
    exact (cross_at_singleton_bound hx hw hwre hq).2.2
  · subst z
    obtain ⟨w, rfl, hw, hwre⟩ := singleton_ratio hx hy
      (by simpa only [show x+x+y = x+y+x by ring] using hsum)
    rw [show qval x (x*w) x = x^2*qval 1 1 w by simp only [qval,symmetricQuadratic]; ring] at hq ⊢
    rw [norm_mul, norm_pow, hx, one_pow, one_mul] at hq
    rw [show hval x (x*w) x = x*(1-w)-4*x^2*(w^2-1) by simp only [hval]; ring]
    exact (cross_at_singleton_bound hx hw hwre hq).2.1
  · subst z
    obtain ⟨w, rfl, hw, hwre⟩ := singleton_ratio hy hx
      (by simpa only [show y+y+x = x+y+y by ring] using hsum)
    rw [show qval (y*w) y y = y^2*qval 1 1 w by simp only [qval,symmetricQuadratic]; ring] at hq ⊢
    rw [norm_mul, norm_pow, hy, one_pow, one_mul] at hq
    rw [show hval (y*w) y y = y*(w-1)-4*y^2*(w^2-1) by simp only [hval]; ring]
    exact (cross_at_singleton_bound hy hw hwre hq).1

/-- A uniform scalar bound along the positive part of the local path. -/
theorem localFreePath_polydiskNorm_le :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      polydiskNorm (localFreePath t) ≤ ENNReal.ofReal (localFreeBaseNorm + (7/5) * t) := by
  let f : (Fin 3 → ℂ) → ℝ := fun z => Complex.normSq (eval z equilateralPolynomial)
  let g : (Fin 3 → ℂ) → ℝ := fun z =>
    2 * (conj (eval z equilateralPolynomial) * eval z localFreeDirection).re
  have hK : IsCompact (Torus 3) := by
    convert isCompact_univ_pi (fun _ : Fin 3 => isCompact_sphere (0 : ℂ) 1) using 1
    ext z
    simp [Torus, Metric.mem_sphere, dist_zero_right]
  have hf : Continuous f := by
    simp only [f, ← Complex.sq_norm]
    exact (continuous_scalar_eval _).norm.pow _
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp (continuous_scalar_eval _)).mul (continuous_scalar_eval _)))
  have hA (z) (hz : z ∈ Torus 3) : f z ≤ localFreeBaseNorm^2 := by
    simpa [f, localFreeBaseNorm, eval_equilateral_qval, qval] using equilateral_normSq_le (hz 0) (hz 1) (hz 2)
  have hB (z) (hz : z ∈ Torus 3) (e : f z = localFreeBaseNorm^2) : g z ≤ (8/3) * localFreeBaseNorm := by
    have hq : ‖qval (z 0) (z 1) (z 2)‖ = localFreeBaseNorm := by
      apply (sq_eq_sq₀ (norm_nonneg _) localFreeBaseNorm_pos.le).mp
      simpa [f, ← Complex.sq_norm, eval_equilateral_qval] using e
    have h := cross_at_equilateral_normer (hz 0) (hz 1) (hz 2) hq
    simp only [g,eval_equilateral_qval,eval_localFreeDirection]
    linarith only [h]
  obtain ⟨ε₀, hε₀, hsmall⟩ := compact_linear_perturbation_upper hK hf hg
      (by linarith only [localFreeBaseNorm_pos] : (8/3)*localFreeBaseNorm < (41/15)*localFreeBaseNorm) hA hB
  let V : (Fin 3 → ℂ) → ℝ := fun z => Complex.normSq (eval z localFreeDirection)
  have hV : Continuous V := by
    simp only [V, ← Complex.sq_norm]
    exact (continuous_scalar_eval _).norm.pow _
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn (show (Torus 3).Nonempty from
      ⟨fun _ => 1, fun _ => norm_one⟩) hV.continuousOn
  have hW : 0 ≤ V w := Complex.normSq_nonneg _
  have hSpos := localFreeBaseNorm_pos
  have hD : 0 < 15 * (V w + 1) := by positivity
  refine ⟨min ε₀ (localFreeBaseNorm / (15*(V w+1))), lt_min hε₀ (div_pos localFreeBaseNorm_pos hD), ?_⟩
  intro t ht htε
  have htD : t * (15 * (V w + 1)) ≤ localFreeBaseNorm :=
    (le_div_iff₀ hD).mp (htε.trans (min_le_right _ _))
  rw [polydiskNorm_eq_torusNorm]
  refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm]
  have he : Complex.normSq (eval z.val (localFreePath t)) =
      f z.val + t*g z.val + t^2*V z.val := by
    simp only [localFreePath, map_add, map_mul, eval_C, Complex.normSq_add, Complex.normSq_mul,
      Complex.normSq_ofReal, f, g, V, Complex.conj_ofReal]
    have hh : (eval z.val equilateralPolynomial * conj (eval z.val localFreeDirection)).re =
        (conj (eval z.val equilateralPolynomial) * eval z.val localFreeDirection).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [show eval z.val equilateralPolynomial *
      ((t:ℂ)*conj (eval z.val localFreeDirection)) =
      (t:ℂ)*(eval z.val equilateralPolynomial * conj (eval z.val localFreeDirection)) by ring]
    rw [Complex.mul_re (t : ℂ)
      (eval z.val equilateralPolynomial * conj (eval z.val localFreeDirection))]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hh]
    ring
  rw [he]
  have hfirst := hsmall t ht (htε.trans (min_le_left _ _)) z.val z.property
  have hVlim : t * V z.val ≤ localFreeBaseNorm/15 := by
    have hVz : V z.val ≤ V w := hmax z.property
    have hvt : t * V w ≤ localFreeBaseNorm/15 := by nlinarith only [htD, ht]
    exact (mul_le_mul_of_nonneg_left hVz ht).trans hvt
  have hrem := mul_le_mul_of_nonneg_left hVlim ht
  nlinarith only [hfirst, hrem, sq_nonneg t]

end Tridisk.FreeCoordinate
