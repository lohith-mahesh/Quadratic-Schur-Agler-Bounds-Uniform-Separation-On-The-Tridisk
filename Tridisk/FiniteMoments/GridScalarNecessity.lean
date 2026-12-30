import Tridisk.FiniteMoments.GridScalarSampling
import Tridisk.Homogeneous.QuadraticLowerBound
import Tridisk.Foundations.CoordinateChanges
import Mathlib.Order.Interval.Set.Infinite

/-!
# Why scalar finite-grid tests need a correction

In each first-coordinate circle the equilateral quadratic has nonzero leading
and constant coefficients. A fixed modulus level on that circle is therefore
a finite set. One rotation misses all the finitely many measured maximizers.
-/

namespace Tridisk.FiniteMoments.Grid

open Polynomial Complex
open scoped ENNReal BigOperators ComplexConjugate

private theorem quadratic_circle_level_finite (a b c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) (M : ℝ) :
    {w : ℂ | ‖w‖ = 1 ∧ ‖a*w^2+b*w+c‖ = M}.Finite := by
  let P : _root_.Polynomial ℂ := C a*X^2+C b*X+C c
  let Q : _root_.Polynomial ℂ := C (conj c)*X^2+C (conj b)*X+C (conj a)
  let R : _root_.Polynomial ℂ := P*Q-C ((M : ℂ)^2)*X^2
  have hdeg (a b c : ℂ) (ha : a ≠ 0) :
      (C a*X^2+C b*X+C c : _root_.Polynomial ℂ).natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact (natDegree_mul_le ..).trans (by simp only [natDegree_C, natDegree_X_pow, zero_add, le_rfl])
        · exact (natDegree_mul_le ..).trans (by simp)
      · simp
    · simpa [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X] using ha
  have hP : P.natDegree = 2 := hdeg a b c ha
  have hQ : Q.natDegree = 2 := hdeg _ _ _ (by simpa)
  have hPQ : (P * Q).natDegree = 4 := by
    rw [natDegree_mul (by intro h; simp [h] at hP) (by intro h; simp [h] at hQ), hP, hQ]
  have hR : R ≠ 0 := by
    intro h
    have he : P*Q = C ((M : ℂ)^2)*X^2 := sub_eq_zero.mp h
    have h₂ : (C ((M : ℂ)^2)*X^2).natDegree ≤ 2 :=
      (natDegree_mul_le ..).trans (by simp only [natDegree_C, natDegree_X_pow, zero_add, le_rfl])
    rw [← he,hPQ] at h₂
    omega
  refine (R.rootSet_finite ℂ).subset ?_
  intro w hw
  have hnorm : ‖w‖ = 1 := hw.1
  have hval : ‖a*w^2+b*w+c‖ = M := hw.2
  have hw0 : w ≠ 0 := by intro h; simp [h] at hnorm
  have hconj : conj w = w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one, inv_mul_cancel₀ hw0]
  have hPval : P.eval w = a*w^2+b*w+c := by simp [P]
  have hQval : Q.eval w = w^2 * conj (P.eval w) := by
    simp only [Q, hPval, map_add, map_mul, map_pow, hconj, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp [hw0]; ring
  have hzero : R.eval w = 0 := by
    simp only [R, eval_sub, eval_mul, eval_C, eval_X, eval_pow, hQval]
    calc
      _ = w^2 * (P.eval w * conj (P.eval w)) - (M : ℂ)^2 * w^2 := by ring
      _ = _ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hPval, hval, Complex.ofReal_pow]
        ring
  exact (mem_rootSet.mpr ⟨hR, by simpa using hzero⟩)

private def firstRotate (w : ℂ) : Fin 3 → ℂ := ![w,1,1]

theorem equilateral_slice_level_finite (z : Torus 3) (M : ℝ) :
    {w : ℂ | ‖w‖ = 1 ∧ ‖MvPolynomial.eval z.val
      (coordinateScale (firstRotate w) equilateralPolynomial)‖ = M}.Finite := by
  let a : ℂ := (alpha : ℂ) * z.val 0 ^ 2
  let b : ℂ := -2 * z.val 0 * (z.val 1 + z.val 2)
  let c : ℂ := (alpha : ℂ)*(z.val 1 ^ 2 + z.val 2 ^ 2)-2*z.val 1*z.val 2
  have hz0 (i : Fin 3) : z.val i ≠ 0 := by
    intro h; have he := z.property i; simp [h] at he
  have hα₀ : 0 < alpha := by linarith only [alpha_bounds.1]
  have hα₁ : alpha < 1 := by linarith only [alpha_bounds.2]
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα₀.ne') (pow_ne_zero _ (hz0 0))
  have hc : c ≠ 0 := by
    intro h
    change (alpha : ℂ)*(z.val 1 ^ 2 + z.val 2 ^ 2)-2*z.val 1*z.val 2 = 0 at h
    have hle := norm_add_le (z.val 1 ^ 2) (z.val 2 ^ 2)
    simp only [norm_pow, z.property 1, z.property 2, one_pow] at hle
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_mul, norm_mul, norm_mul, z.property 1, z.property 2,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα₀.le] at hn
    norm_num at hn
    nlinarith only [hn, hle, hα₀.le, hα₁]
  have he (w : ℂ) :
      MvPolynomial.eval z.val (coordinateScale (firstRotate w) equilateralPolynomial) =
        a*w^2+b*w+c := by
    rw [eval_coordinateScale, equilateralPolynomial, eval_symmetricCoefficients]
    simp [firstRotate,a,b,c,symmetricQuadratic]
    ring
  simpa only [he] using quadratic_circle_level_finite a b c ha hc M

/-- A finite set of scalar samples always misses the maximizing set after
some unimodular first-coordinate rotation. -/
theorem finite_grid_misses_equilateral_max (s : Finset (Torus 3)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z ∈ s,
      ENNReal.ofReal ‖MvPolynomial.eval z.val
        (coordinateScale (firstRotate w) equilateralPolynomial)‖ <
      torusNorm (coordinateScale (firstRotate w) equilateralPolynomial) := by
  classical
  obtain ⟨z₀,hz₀⟩ := exists_torus_norming_point equilateralPolynomial
  let M := ‖MvPolynomial.eval z₀.val equilateralPolynomial‖
  let bad (z : Torus 3) :=
    {w : ℂ | ‖w‖ = 1 ∧ ‖MvPolynomial.eval z.val
      (coordinateScale (firstRotate w) equilateralPolynomial)‖ = M}
  have hb : (⋃ z ∈ s, bad z).Finite :=
    s.finite_toSet.biUnion (fun z _ => equilateral_slice_level_finite z M)
  let a : ℝ := 0
  let I := Set.Ioo a (a+2*Real.pi)
  have hi : I.Infinite := Set.Ioo_infinite (by dsimp [a]; positivity)
  have hj : (angleExp '' I).Infinite := (Set.infinite_image_iff (angleExp_injOn a)).mpr hi
  have hn : ∃ u ∈ angleExp '' I, u ∉ ⋃ z ∈ s, bad z := by
    by_contra h
    push_neg at h
    exact hj (hb.subset h)
  obtain ⟨w,⟨t,ht,rfl⟩,hw⟩ := hn
  refine ⟨angleExp t,angleExp_norm t, fun z hz => ?_⟩
  let r := firstRotate (angleExp t)
  have hr (i : Fin 3) : ‖r i‖ = 1 := by fin_cases i <;> simp [r, firstRotate, angleExp_norm]
  have hEq : torusNorm (coordinateScale r equilateralPolynomial) = torusNorm equilateralPolynomial := by
    rw [← polydiskNorm_eq_torusNorm, ← polydiskNorm_eq_torusNorm]
    exact polydiskNorm_coordinateRotation _ r hr
  change ENNReal.ofReal ‖MvPolynomial.eval z.val (coordinateScale r equilateralPolynomial)‖ < _
  have hle : ENNReal.ofReal ‖MvPolynomial.eval z.val (coordinateScale r equilateralPolynomial)‖ ≤
      torusNorm (coordinateScale r equilateralPolynomial) :=
    le_iSup (fun z : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval z.val
      (coordinateScale r equilateralPolynomial)‖) z
  apply hle.lt_of_ne
  intro he
  rw [hEq, hz₀] at he
  have he' : ‖MvPolynomial.eval z.val (coordinateScale r equilateralPolynomial)‖ = M :=
    (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp he
  exact hw (Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, angleExp_norm _, he'⟩⟩)

private theorem coordinateScale_quadratic (r : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) :
    coordinateScale r (quadraticPolynomial A) =
      quadraticPolynomial (fun i j => A i j * r i * r j) := by
  rw [map_quadraticPolynomial, quadraticPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [coordinateScale_X, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul]
  ring

/-- Without a correction, inequalities at any finite set of torus samples
do not imply the scalar unit-ball constraint, even for quadratics. -/
theorem finite_scalar_samples_not_certificate (s : Finset (Torus 3)) :
    ∃ p : Polynomial 3, p.totalDegree ≤ 2 ∧
      (∀ z ∈ s, ‖MvPolynomial.eval z.val p‖ ≤ 1) ∧ 1 < torusNorm p := by
  classical
  let z₁ : Torus 3 := ⟨1, fun _ => norm_one⟩
  let S := insert z₁ s
  have hS : S.Nonempty := ⟨z₁, Finset.mem_insert_self ..⟩
  obtain ⟨w,hw,hm⟩ := finite_grid_misses_equilateral_max S
  let p₀ := coordinateScale (firstRotate w) equilateralPolynomial
  obtain ⟨z,hz⟩ := exists_torus_norming_point p₀
  let M := ‖MvPolynomial.eval z.val p₀‖
  let L := S.sup' hS (fun z => ‖MvPolynomial.eval z.val p₀‖)
  have hsample (x : Torus 3) (hx : x ∈ S) : ‖MvPolynomial.eval x.val p₀‖ < M := by
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp ?_
    exact (hm x hx).trans_eq hz
  obtain ⟨y,hy,hL⟩ := Finset.exists_mem_eq_sup' hS (fun y => ‖MvPolynomial.eval y.val p₀‖)
  have hLM : L < M := hL.trans_lt (hsample y hy)
  have hL₀ : 0 ≤ L := by rw [show L = _ from hL]; exact norm_nonneg _
  let μ : ℝ := (L+M)/2
  have hμ : 0 < μ := by dsimp only [μ]; linarith only [hLM,hL₀]
  let p := MvPolynomial.C ((μ : ℂ)⁻¹) * p₀
  have hdeg : p₀.totalDegree ≤ 2 := by
    dsimp only [p₀, equilateralPolynomial]
    rw [coordinateScale_quadratic]
    exact quadraticPolynomial_totalDegree_le _
  have heval (y : Torus 3) : ‖MvPolynomial.eval y.val p‖ =
      ‖MvPolynomial.eval y.val p₀‖ / μ := by
    simp only [p, map_mul, MvPolynomial.eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hμ.le, div_eq_mul_inv]
    ring
  have hp : p.totalDegree ≤ 2 := by
    calc
      _ ≤ (MvPolynomial.C ((μ : ℂ)⁻¹) : Tridisk.Polynomial 3).totalDegree + p₀.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = p₀.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ 2 := hdeg
  refine ⟨p, hp, ?_, ?_⟩
  · intro y hy
    rw [heval, div_le_iff₀ hμ, one_mul]
    have hy' : y ∈ S := Finset.mem_insert_of_mem hy
    have hLe : ‖MvPolynomial.eval y.val p₀‖ ≤ L :=
      Finset.le_sup' (s := S) (b := y) (fun z : Torus 3 => ‖MvPolynomial.eval z.val p₀‖) hy'
    exact hLe.trans (by dsimp only [μ]; linarith only [hLM])
  · refine lt_of_lt_of_le ?_ (le_iSup (fun z : Torus 3 =>
      ENNReal.ofReal ‖MvPolynomial.eval z.val p‖) z)
    rw [heval, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr
    rw [lt_div_iff₀ hμ, one_mul]
    change μ < M
    dsimp only [μ]
    linarith only [hLM]

end Tridisk.FiniteMoments.Grid
