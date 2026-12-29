import Tridisk.RealGraded.ShortcutBlocks
import Tridisk.RealGraded.ShortcutScalar
import Tridisk.Foundations.QuadraticVariational
import Tridisk.Foundations.CoordinateChanges
import Tridisk.Homogeneous.CertifiedSharpBound

/-! The shortcut estimate bounds only the pinned endpoint corner; it does
not bound the norm of the whole operator evaluation. -/

namespace Tridisk.RealGraded

open scoped ENNReal

private theorem quadraticPairing_scale_le {ι : Type} [Fintype ι]
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (w : Fin 3 → ι → ℂ) (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ i, ∑ k, ‖w i k‖ ^ 2 = (r i)^2) :
    ‖quadraticPairing A w‖ ≤
      gamma * (polydiskNorm (coordinateScale (fun i => (r i : ℂ)) (quadraticPolynomial A))).toReal := by
  classical
  let R (i : Fin 3) : ℂ := r i
  let scaledA : Matrix (Fin 3) (Fin 3) ℂ := fun i j => A i j * (R i * R j)
  let col (i : Fin 3) (k : ι) : ℂ := w i k / R i
  have hc (i : Fin 3) : ∑ k, ‖col i k‖ ^ 2 ≤ 1 := by
    by_cases h0 : r i = 0
    · simp [col, R, h0]
    · rw [show (∑ k, ‖col i k‖ ^ 2) = (∑ k, ‖w i k‖ ^ 2) / (r i)^2 by
        simp [col, R, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr i), Finset.sum_div]]
      rw [hw, div_self (pow_ne_zero _ h0)]
  have hrebuild (i : Fin 3) (k : ι) : R i * col i k = w i k := by
    by_cases h0 : r i = 0
    · have hp : ‖w i k‖ ^ 2 ≤ ∑ j, ‖w i j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖w i j‖) (Finset.mem_univ _)
      rw [hw, h0, zero_pow (by decide : 2 ≠ 0)] at hp
      have hnorm : ‖w i k‖ = 0 := by nlinarith only [hp]
      simp [R, h0, norm_eq_zero.mp hnorm]
    · dsimp [col]
      have hn : R i ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      field_simp [hn]
  have hpair : quadraticPairing scaledA col = quadraticPairing A w := by
    unfold quadraticPairing
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaledA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hrebuild i k, ← hrebuild j k]
    ring
  have hsym : scaledA.IsSymm := by
    ext i j
    dsimp [scaledA]
    rw [show A j i = A i j from congrFun (congrFun hA i) j, mul_comm (R j)]
  have hpoly : quadraticPolynomial scaledA = coordinateScale R (quadraticPolynomial A) := by
    rw [map_quadraticPolynomial]
    simp only [coordinateScale_X, quadraticPolynomial, scaledA, MvPolynomial.C_mul,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound := (quadraticPairing_le_schurAglerNorm scaledA col hc).trans
    (homogeneous_schurAgler_upper scaledA hsym)
  rw [hpair, hpoly] at hbound
  have hb : ENNReal.ofReal gamma * polydiskNorm (coordinateScale R (quadraticPolynomial A)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top _).ne
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal, gamma_pos.le] using ENNReal.toReal_mono hb hbound

/-- The moment estimate from the mixed Gram and independent shortcut slack. -/
theorem shortcutMoment_bound_of_slack {ι : Type} [Fintype ι]
    (u v : Fin 3 → ι → ℂ) (b : Fin 3 → ℂ)
    (hs : ∀ i, let s := ((∑ k, ‖u i k‖ ^ 2) + (∑ k, ‖v i k‖ ^ 2)) / 2
      s ≤ 1 ∧ ‖b i‖ ≤ 1 - s)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    ‖(∑ i, l i * b i) + ∑ i, ∑ j, A i j * (∑ k, v i k * u j k)‖ ≤
      gamma * (polydiskNorm (mixedQuadratic c l A)).toReal := by
  let s (i : Fin 3) := ((∑ k, ‖u i k‖ ^ 2) + (∑ k, ‖v i k‖ ^ 2)) / 2
  let r (i : Fin 3) := Real.sqrt (s i)
  let w (i : Fin 3) := polarizedColumn (v i) (u i)
  have hs₀ (i : Fin 3) : 0 ≤ s i := by
    dsimp [s]
    positivity
  have hr (i : Fin 3) : (r i)^2 = s i := Real.sq_sqrt (hs₀ i)
  have hw (i : Fin 3) : ∑ k, ‖w i k‖ ^ 2 = (r i)^2 := by
    rw [polarizedColumn_normSq, hr]
    unfold s
    ring
  have hm (i j : Fin 3) : (∑ k, w i k * w j k) = ∑ k, v i k * u j k := by
    change (∑ k, polarizedColumn (v i) (u i) k * polarizedColumn (v j) (u j) k) = _
    rw [polarizedColumn_bilinear]
    simp_rw [mul_comm (u i _)]
    rw [← hcomm i j]
    ring
  let scaled := coordinateScale (fun i => (r i : ℂ)) (quadraticPolynomial A)
  obtain ⟨z, hz⟩ := exists_torus_norming_point scaled
  let x (i : Fin 3) := (r i : ℂ) * z.val i
  have hx (i : Fin 3) : ‖x i‖ = r i := by
    have hi := z.property i
    simp [x, norm_mul, hi, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_nonneg, r]
  have hxd : x ∈ ClosedPolydisk 3 := fun i => by
    rw [hx, ← sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one, hr]
    simpa using (hs i).1
  have hmax : (polydiskNorm scaled).toReal = ‖MvPolynomial.eval x (quadraticPolynomial A)‖ := by
    rw [polydiskNorm_eq_torusNorm, hz, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact congrArg norm (eval_coordinateScale _ _ _)
  have hq := quadraticPairing_scale_le A hA w r (fun i => Real.sqrt_nonneg _) hw
  change ‖quadraticPairing A w‖ ≤ gamma * (polydiskNorm scaled).toReal at hq
  rw [hmax] at hq
  have hlin : ‖∑ i, l i * b i‖ ≤ ∑ i, ‖l i‖ * (1 - s i) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs i).2 (norm_nonneg _)
  let S := ∑ i, ‖l i‖ * (1 - s i)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hs i).1))
  have hSγ : S ≤ gamma * S :=
    le_mul_of_one_le_left hS (by linarith only [gamma_bounds.1])
  have hscalar := quadratic_value_add_linear_slack_le c l x A hxd
  simp_rw [hx, hr] at hscalar
  unfold quadraticPairing at hq
  simp_rw [hm] at hq
  calc
    _ ≤ ‖∑ i, l i * b i‖ + ‖∑ i, ∑ j, A i j * (∑ k, v i k * u j k)‖ :=
      norm_add_le _ _
    _ ≤ gamma * S + gamma * ‖MvPolynomial.eval x (quadraticPolynomial A)‖ :=
      add_le_add (hlin.trans hSγ) hq
    _ ≤ _ := by
      rw [← mul_add, add_comm S]
      exact mul_le_mul_of_nonneg_left hscalar gamma_pos.le

/-- The analytic and quadratic estimates applied to the actual pinned
linear and quadratic moments of a shortcut tuple. -/
theorem shortcutMoment_bound {ι : Type} [Fintype ι]
    (u v : Fin 3 → ι → ℂ) (b : Fin 3 → ℂ)
    (hT : ∀ i, ‖shortcutBlock (u i) (v i) (b i)‖ ≤ 1)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    ‖(∑ i, l i * b i) + ∑ i, ∑ j, A i j * (∑ k, v i k * u j k)‖ ≤
      gamma * (polydiskNorm (mixedQuadratic c l A)).toReal :=
  shortcutMoment_bound_of_slack u v b (fun i => shortcutBlock_slack _ _ _ (hT i)) hcomm c l A hA

/-- A commuting shortcut tuple constructed from its successive blocks. -/
noncomputable def shortcutTuple {ι : Type} [Fintype ι]
    (u v : Fin 3 → ι → ℂ) (b : Fin 3 → ℂ)
    (hT : ∀ i, ‖shortcutBlock (u i) (v i) (b i)‖ ≤ 1)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) :
    ContractionTuple 3 (ThreeGradeSpace ι) where
  operator i := shortcutBlock (u i) (v i) (b i)
  contractive := hT
  commutes i j := by
    show shortcutBlock (u i) (v i) (b i) * shortcutBlock (u j) (v j) (b j) = _
    rw [shortcutBlock_mul, shortcutBlock_mul, hcomm i j]

private theorem eval_mixedQuadratic_shortcutCorner {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : Fin 3 → ι → ℂ) (b : Fin 3 → ℂ)
    (hT : ∀ i, ‖shortcutBlock (u i) (v i) (b i)‖ ≤ 1)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    evaluate (mixedQuadratic c l A) (shortcutTuple u v b hT hcomm)
        (EuclideanSpace.single none 1) (some none) =
      (∑ i, l i * b i) + ∑ i, ∑ j, A i j * (∑ k, v i k * u j k) := by
  classical
  rw [← evaluationHom_eq_evaluate]
  simp only [mixedQuadratic, map_add, map_sum, map_mul,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, evaluationHom_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    map_quadraticPolynomial, shortcutTuple]
  simp [shortcutBlock_mul, threeGradeCorner, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
  congr 1
  · change EuclideanSpace.proj (some none) (∑ i, l i • (shortcutBlock (u i) (v i) (b i))
        (EuclideanSpace.single none 1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (l i • (shortcutBlock (u i) (v i) (b i)) (EuclideanSpace.single none 1)) (some none) = _
    simp [PiLp.smul_apply, EuclideanSpace.single_apply]
  · change EuclideanSpace.proj (some none) (∑ i, ∑ j, (A i j) • (∑ k, v i k * u j k) •
          (EuclideanSpace.single (some none) 1 : ThreeGradeSpace ι)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((A i j) • (∑ k, v i k * u j k) •
          (EuclideanSpace.single (some none) 1 : ThreeGradeSpace ι)) (some none) = _
    simp [PiLp.smul_apply, EuclideanSpace.single_apply]

private theorem homogeneous_one_as_sum {d : ℕ} (p : Polynomial d) (hp : p.IsHomogeneous 1) :
    ∃ l : Fin d → ℂ, p = ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i := by
  classical
  refine ⟨fun i => p.coeff (Finsupp.single i 1), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  by_cases hm : m ∈ p.support
  · have hdegree := hp (MvPolynomial.mem_support_iff.mp hm)
    have hcard : (Finsupp.toMultiset m).card = 1 := by
      rw [Finsupp.card_toMultiset, Finsupp.weight_apply] at *
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdegree
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
    have hm' : m = Finsupp.single i 1 := by
      apply Multiset.toFinsupp.symm.injective
      change Finsupp.toMultiset m = _
      simpa using hi
    subst m
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hn : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
        intro h
        have hh := congrArg (fun a : Fin d →₀ ℕ => a i) h
        simp [Finsupp.single_apply, hji] at hh
      simp [hn]
    · simp
  · rw [MvPolynomial.not_mem_support_iff.mp hm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · have hc : p.coeff (Finsupp.single i 1) = 0 := by
        exact MvPolynomial.not_mem_support_iff.mp (by simpa [← hi] using hm)
      simp [hc]
    · simp

theorem mixedQuadratic_surjective (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ∃ c l A, A.IsSymm ∧ mixedQuadratic c l A = p := by
  classical
  obtain ⟨l, hl⟩ := homogeneous_one_as_sum _ (MvPolynomial.homogeneousComponent_isHomogeneous 1 p)
  obtain ⟨A, hsym, hA⟩ := exists_symmetric_quadraticPolynomial _
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 p)
  refine ⟨p.coeff 0, l, A, hsym, ?_⟩
  rw [mixedQuadratic, ← hl, hA, ← MvPolynomial.homogeneousComponent_zero]
  have hsum : (∑ k ∈ Finset.range 3, MvPolynomial.homogeneousComponent k p) = p := by
    calc
      _ = ∑ k ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent k p := by
        apply (Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)).symm
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range, not_lt] at hk
        omega
      _ = _ := MvPolynomial.sum_homogeneousComponent p
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] using hsum

/-- Proposition 6.3 for every scalar tridisk polynomial of degree at most
two. The conclusion is the corner from the input grade to the final grade. -/
theorem shortcutCorner_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : Fin 3 → ι → ℂ) (b : Fin 3 → ℂ)
    (hT : ∀ i, ‖shortcutBlock (u i) (v i) (b i)‖ ≤ 1)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ‖evaluate p (shortcutTuple u v b hT hcomm) (EuclideanSpace.single none 1) (some none)‖ ≤
      gamma * (polydiskNorm p).toReal := by
  obtain ⟨c, l, A, hA, rfl⟩ := mixedQuadratic_surjective p hp
  rw [eval_mixedQuadratic_shortcutCorner]
  exact shortcutMoment_bound u v b hT hcomm c l A hA

end Tridisk.RealGraded
