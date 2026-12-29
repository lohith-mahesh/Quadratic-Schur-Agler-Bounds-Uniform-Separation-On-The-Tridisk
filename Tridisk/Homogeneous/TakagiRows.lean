import Tridisk.Homogeneous.TakagiNormalForm

/-! Weighted-row Takagi normalization for the rank-two primal case. -/

namespace Tridisk

open Matrix Module
open scoped Matrix InnerProductSpace
open ComplexConjugate

variable {d : ℕ}

section RealHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

private theorem exists_nonnegative_takagi_vector [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E)
    (hI : ∀ x, T (Complex.I • x) = -(Complex.I • T x))
    (hS : ∀ x y, ⟪T x, y⟫_ℂ = conj ⟪x, T y⟫_ℂ) :
    ∃ (v : E) (t : ℝ), ‖v‖ = 1 ∧ 0 ≤ t ∧ T v = (t : ℂ) • v := by
  obtain ⟨b, s, hs, hb⟩ := exists_takagi_basis T hI hS
  let i : Fin (finrank ℂ E) := ⟨0, Module.finrank_pos⟩
  exact ⟨b i, s i, b.orthonormal.1 i, hs i, hb i⟩

private theorem exists_takagi_vector_orthogonal_to_fixed_family
    [FiniteDimensional ℂ E] {ι : Type*} (T : E →ₗ[ℝ] E)
    (hI : ∀ x, T (Complex.I • x) = -(Complex.I • T x))
    (hS : ∀ x y, ⟪T x, y⟫_ℂ = conj ⟪x, T y⟫_ℂ)
    (v : ι → E) (hfix : ∀ i, T (v i) = v i)
    (hN : Nontrivial (Submodule.span ℂ (Set.range v))ᗮ) :
    ∃ (w : E) (t : ℝ), ‖w‖ = 1 ∧ 0 ≤ t ∧ T w = (t : ℂ) • w ∧
      ∀ i, ⟪v i, w⟫_ℂ = 0 := by
  let S := Submodule.span ℂ (Set.range v)
  letI : Nontrivial Sᗮ := hN
  have hInv (x : Sᗮ) : T (x : E) ∈ Sᗮ := by
    apply (S.mem_orthogonal' _).mpr
    have hle : S ≤ LinearMap.ker (innerSL ℂ (T (x : E))).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hxy := (S.mem_orthogonal' _).mp x.property (v j)
        (Submodule.subset_span (Set.mem_range_self j))
      change ⟪T (x : E), v j⟫_ℂ = 0
      rw [hS, hfix, hxy, map_zero]
    intro y hy
    exact hle hy
  let T' : Sᗮ →ₗ[ℝ] Sᗮ :=
    { toFun := fun x => ⟨T (x : E), hInv x⟩
      map_add' := fun x y => Subtype.ext (map_add T (x : E) (y : E))
      map_smul' := fun r x => Subtype.ext (map_smul T r (x : E)) }
  obtain ⟨w, t, hw, ht, hTw⟩ := exists_nonnegative_takagi_vector T'
    (fun x => Subtype.ext (hI (x : E))) (fun x y => hS (x : E) (y : E))
  exact ⟨w, t, hw, ht, congrArg Subtype.val hTw, fun i =>
    (S.mem_orthogonal _).mp w.property (v i) (Submodule.subset_span (Set.mem_range_self i))⟩

end RealHilbert

/-- A dual bound by the identity bounds every nonzero real-block eigenvector's
eigenvalue by one. -/
theorem quadraticBlock_eigen_le_one (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : (1 - quadraticBlock A).PosSemidef)
    {x : RealGramIndex d → ℝ} {s : ℝ} (hx : x ≠ 0)
    (he : quadraticBlock A *ᵥ x = s • x) : s ≤ 1 := by
  have h := hA.2 x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← one_sub_mul] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (dotProduct_star_self_pos_iff.mpr hx))

/-- Zero trace pairing between two positive semidefinite matrices forces their
product to vanish, as required by complementary slackness. -/
theorem posSemidef_mul_eq_zero_of_trace_mul_eq_zero {ι : Type*} [Fintype ι]
    {L K : Matrix ι ι ℝ} (hL : L.PosSemidef) (hK : K.PosSemidef)
    (ht : Matrix.trace (L * K) = 0) : L * K = 0 := by
  classical
  let S := hK.sqrt
  have hS : Sᴴ = S := hK.posSemidef_sqrt.isHermitian
  have htrace : Matrix.trace (Sᴴ * L * S) = 0 := by
    rw [hS, Matrix.trace_mul_cycle, show S * S = K from hK.sqrt_mul_self, Matrix.trace_mul_comm K L, ht]
  have hpos := hL.conjTranspose_mul_mul_same S
  have hcol (j : ι) : L *ᵥ (S *ᵥ Pi.single j 1) = 0 := by
    let e : ι → ℝ := Pi.single j 1
    have hdiag (i : ι) : 0 ≤ (Sᴴ * L * S) i i := by
      simpa only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct] using
        hpos.2 (Pi.single i (1 : ℝ))
    have hz : (Sᴴ * L * S) j j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hdiag i)).mp htrace j (Finset.mem_univ j)
    apply (hL.dotProduct_mulVec_zero_iff (S *ᵥ e)).mp
    have he : star e ⬝ᵥ (Sᴴ * L * S) *ᵥ e = 0 := by
      simpa only [e, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct] using hz
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star] at he
    exact he
  have hLS : L * S = 0 := by
    ext i j
    have hj := congrFun (hcol j) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hj
    exact hj
  rw [← hK.sqrt_mul_self, ← Matrix.mul_assoc, hLS, Matrix.zero_mul]

noncomputable def conjugateMatrixOperator (A : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun x := (star (A *ᵥ (x : Fin d → ℂ)) : Fin d → ℂ)
  map_add' x y := by
    change star (A *ᵥ ((x : Fin d → ℂ) + y)) = star (A *ᵥ x) + star (A *ᵥ y)
    rw [Matrix.mulVec_add, star_add]
  map_smul' r x := by
    change star (A *ᵥ ((r : ℂ) • (x : Fin d → ℂ))) = (r : ℂ) • star (A *ᵥ x)
    rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

theorem conjugateMatrixOperator_anti (A : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    conjugateMatrixOperator A (Complex.I • x) = -(Complex.I • conjugateMatrixOperator A x) := by
  change star (A *ᵥ (Complex.I • (x : Fin d → ℂ))) = -(Complex.I • star (A *ᵥ x))
  rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_I, neg_smul]

theorem conjugateMatrixOperator_symm (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪conjugateMatrixOperator A x, y⟫_ℂ = conj ⟪x, conjugateMatrixOperator A y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change (y : Fin d → ℂ) ⬝ᵥ star (star (A *ᵥ x)) =
    star (star (A *ᵥ y) ⬝ᵥ star (x : Fin d → ℂ))
  rw [star_star, ← star_dotProduct_star, star_star, star_star]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

noncomputable def takagiMatrix (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis)ᴴ

@[simp] theorem takagiMatrix_apply (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (i j : Fin d) : takagiMatrix b i j = star (b i j) := rfl

theorem takagiMatrix_unitary (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    takagiMatrix b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let Q := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis
  have hQ := (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  rw [Matrix.mem_unitaryGroup_iff]
  change star Q * star (star Q) = 1
  rw [star_star]
  exact (Matrix.mem_unitaryGroup_iff').mp hQ

theorem takagi_factor_of_basis (A : Matrix (Fin d) (Fin d) ℂ)
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (s : Fin d → ℝ)
    (hb : ∀ j, conjugateMatrixOperator A (b j) = (s j : ℂ) • b j) :
    A = (takagiMatrix b)ᵀ * Matrix.diagonal (fun i => (s i : ℂ)) * takagiMatrix b := by
  let Q := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis
  have hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hQentry (i j : Fin d) : Q i j = b j i := rfl
  let W := Qᴴ
  have hM : A * Q = Wᵀ * Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i j
    have hv := congrArg (fun v : EuclideanSpace ℂ (Fin d) => star (v i)) (hb j)
    change star (star ((A *ᵥ (b j : Fin d → ℂ)) i)) = star ((s j : ℂ) * b j i) at hv
    simp only [star_star, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal] at hv
    rw [Matrix.mul_diagonal]
    simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, hQentry, Complex.star_def, mul_comm] using hv
  have hQQ : Q * W = 1 := (Matrix.mem_unitaryGroup_iff.mp hQ)
  calc
    A = (A * Q) * W := by rw [Matrix.mul_assoc, hQQ, Matrix.mul_one]
    _ = _ := by rw [hM]; rfl

section WeightedRows

variable {m : ℕ}

private noncomputable def rotateRows
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (x : Fin m → EuclideanSpace ℂ (Fin d)) (i : Fin m) : EuclideanSpace ℂ (Fin d) :=
  ∑ k : Fin m, ((b i k : ℝ) : ℂ) • x k

private theorem coordinate_mass_rotateRows
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (x : Fin m → EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    ∑ i, ‖rotateRows b x i j‖ ^ 2 = ∑ i, ‖x i j‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin m) := fun k => (x k j).re
  let v : EuclideanSpace ℝ (Fin m) := fun k => (x k j).im
  have hre (i : Fin m) : (rotateRows b x i j).re = b.repr u i := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    change ((∑ k : Fin m, ((b i k : ℝ) : ℂ) • (x k : Fin d → ℂ)) j).re =
      (u : Fin m → ℝ) ⬝ᵥ star (b i : Fin m → ℝ)
    rw [Finset.sum_apply, Complex.re_sum]
    simp [dotProduct, u, Complex.mul_re, mul_comm]
  have him (i : Fin m) : (rotateRows b x i j).im = b.repr v i := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    change ((∑ k : Fin m, ((b i k : ℝ) : ℂ) • (x k : Fin d → ℂ)) j).im =
      (v : Fin m → ℝ) ⬝ᵥ star (b i : Fin m → ℝ)
    rw [Finset.sum_apply, Complex.im_sum]
    simp [dotProduct, v, Complex.mul_im, mul_comm]
  have h (w : EuclideanSpace ℝ (Fin m)) : ∑ i, (b.repr w i) ^ 2 = ∑ i, (w i) ^ 2 := by
    have hn := congrArg (· ^ (2 : ℕ)) (b.repr.norm_map w)
    change ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 at hn
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hn
    simpa only [Real.norm_eq_abs, sq_abs] using hn
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib,
    hre, him, h, u, v]

/-- Real orthogonal rotation of Takagi vectors in the unit eigenspace
makes their rows pairwise orthogonal without changing any column mass. -/
theorem exists_orthogonal_fixed_rows (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (x : Fin m → EuclideanSpace ℂ (Fin d)) (hx : LinearIndependent ℝ x)
    (hfix : ∀ i, conjugateMatrixOperator A (x i) = x i) :
    ∃ y : Fin m → EuclideanSpace ℂ (Fin d),
      (∀ i, conjugateMatrixOperator A (y i) = y i) ∧
      (∀ i, y i ≠ 0) ∧
      (∀ i j, i ≠ j → ⟪y i, y j⟫_ℂ = 0) ∧
      (∀ j, ∑ i, ‖y i j‖ ^ 2 = ∑ i, ‖x i j‖ ^ 2) := by
  classical
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => (⟪x i, x j⟫_ℂ).re
  have hG : G.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change (⟪x j, x i⟫_ℂ).re = (⟪x i, x j⟫_ℂ).re
    simpa [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) (x j) (x i)
  have hreal (i j : Fin m) : ⟪x i, x j⟫_ℂ = (G i j : ℂ) := by
    have hc := conjugateMatrixOperator_symm A hA (x i) (x j)
    rw [hfix, hfix] at hc
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hc
      rw [Complex.conj_im] at hi
      change (⟪x i, x j⟫_ℂ).im = 0
      linarith
  let b := hG.eigenvectorBasis
  let y := rotateRows b x
  refine ⟨y, ?_, ?_, ?_, coordinate_mass_rotateRows b x⟩
  · intro i
    change conjugateMatrixOperator A (∑ k : Fin m, ((b i k : ℝ) : ℂ) • x k) = _
    change conjugateMatrixOperator A (∑ k : Fin m, (b i k : ℝ) • x k) =
      ∑ k : Fin m, (b i k : ℝ) • x k
    simp [hfix]
  · intro i hi
    have hi' : ∑ k : Fin m, (b i k : ℝ) • x k = 0 := hi
    have hz := Fintype.linearIndependent_iff.mp hx (fun k => b i k) hi'
    exact (b.orthonormal.ne_zero i) (by ext k; exact hz k)
  · intro i j hij
    have hGram : ⟪y i, y j⟫_ℂ =
        ↑((b i : Fin m → ℝ) ⬝ᵥ G *ᵥ (b j : Fin m → ℝ)) := by
      simp only [y, rotateRows, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hreal, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hEig : G *ᵥ (b j : Fin m → ℝ) = hG.eigenvalues j • (b j : Fin m → ℝ) :=
      hG.mulVec_eigenvectorBasis j
    rw [hGram, hEig, dotProduct_smul]
    have hb : ((b i : Fin m → ℝ) ⬝ᵥ (b j : Fin m → ℝ)) = 0 := by
      have h := b.orthonormal.2 hij
      change ⟪b i, b j⟫_ℝ = 0 at h
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      change (b j : Fin m → ℝ) ⬝ᵥ star (b i : Fin m → ℝ) = 0 at h
      rwa [star_trivial, dotProduct_comm] at h
    simp [hb]

private theorem unit_dual_bounds_fixed_value (A : Matrix (Fin d) (Fin d) ℂ)
    (hdual : (1 - quadraticBlock A).PosSemidef)
    {x : EuclideanSpace ℂ (Fin d)} {t : ℝ} (hx : x ≠ 0)
    (he : conjugateMatrixOperator A x = (t : ℂ) • x) : t ≤ 1 := by
  have hx' : (x : Fin d → ℂ) ≠ 0 := hx
  have hzero : splitComplex (0 : Fin d → ℂ) = 0 := by funext j; cases j <;> rfl
  have hreal := (quadraticBlock_eigen_iff_conjugate_mulVec A (x : Fin d → ℂ) t).mpr he
  exact quadraticBlock_eigen_le_one A hdual
    (fun h => hx' (splitComplex_injective (h.trans hzero.symm))) hreal

private theorem exists_third_takagi_vector (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (v : Fin 2 → EuclideanSpace ℂ (Fin 3)) (hv : Orthonormal ℂ v)
    (hfix : ∀ i, conjugateMatrixOperator A (v i) = v i) :
    ∃ (w : EuclideanSpace ℂ (Fin 3)) (t : ℝ), ‖w‖ = 1 ∧ 0 ≤ t ∧
      conjugateMatrixOperator A w = (t : ℂ) • w ∧ ∀ i, ⟪v i, w⟫_ℂ = 0 := by
  let S := Submodule.span ℂ (Set.range v)
  have hS : finrank ℂ S = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hv.linearIndependent
  have hdim : finrank ℂ Sᗮ = 1 := by
    have h := S.finrank_add_finrank_orthogonal
    rw [hS, finrank_euclideanSpace_fin] at h
    omega
  exact exists_takagi_vector_orthogonal_to_fixed_family (conjugateMatrixOperator A)
    (conjugateMatrixOperator_anti A) (conjugateMatrixOperator_symm A hA) v hfix
    (Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ Sᗮ))

/-- The normalized three-coordinate Takagi reduction from two independent
weighted primal rows in the unit eigenspace. Column masses are preserved. -/
theorem exists_normalized_takagi_of_weighted_rows (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (hdual : (1 - quadraticBlock A).PosSemidef) (d : Fin 3 → ℝ) (hd : ∑ j, d j = 1)
    (x : Fin 2 → EuclideanSpace ℂ (Fin 3)) (hx : LinearIndependent ℝ x)
    (hfix : ∀ i, conjugateMatrixOperator A (x i) = x i)
    (hdx : ∀ j, d j = ∑ i, ‖x i j‖ ^ 2) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (t r : ℝ),
      W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ t ∈ Set.Icc 0 1 ∧ r ∈ Set.Ioo 0 1 ∧
      A = Wᵀ * Matrix.diagonal (fun i => (![(1 : ℝ), 1, t] i : ℂ)) * W ∧
      (∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2) ∧
      (A.rank ≤ 2 → t = 0) := by
  classical
  obtain ⟨y, hyFix, hyNZ, hyOrth, hyMass⟩ := exists_orthogonal_fixed_rows A hA x hx hfix
  let v (i : Fin 2) := (‖y i‖⁻¹ : ℝ) • y i
  have hvnorm (i : Fin 2) : ‖v i‖ = 1 := by
    have hp := norm_pos_iff.mpr (hyNZ i)
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hvFix (i : Fin 2) : conjugateMatrixOperator A (v i) = v i := by simp [v, hyFix]
  have hV : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j
    · subst j
      simp [inner_self_eq_norm_sq_to_K, hvnorm]
    · rw [if_neg h]
      change ⟪((‖y i‖⁻¹ : ℝ) : ℂ) • y i, ((‖y j‖⁻¹ : ℝ) : ℂ) • y j⟫_ℂ = 0
      simp [inner_smul_left, inner_smul_right, hyOrth i j h]
  obtain ⟨w, t, hw, ht, hTw, hwOrth⟩ := exists_third_takagi_vector A hA v hV hvFix
  let u : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![v 0, v 1, w]
  let s : Fin 3 → ℝ := ![1, 1, t]
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    have hV' := orthonormal_iff_ite.mp hV
    have h01 : ⟪v 0, v 1⟫_ℂ = 0 := by simpa using hV' 0 1
    have h10 : ⟪v 1, v 0⟫_ℂ = 0 := by simpa using hV' 1 0
    have hW (i : Fin 2) : ⟪w, v i⟫_ℂ = 0 := inner_eq_zero_symm.mp (hwOrth i)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, h01, h10, hwOrth, hW, inner_self_eq_norm_sq_to_K, hvnorm, hw]
  have huE (i : Fin 3) : conjugateMatrixOperator A (u i) = (s i : ℂ) • u i := by
    fin_cases i <;> simp [u, s, hvFix, hTw]
  let b : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hu (by simp [finrank_euclideanSpace])).toOrthonormalBasis
      (by simpa using hu)
  have hb (i : Fin 3) : b i = u i := by
    change (b : Fin 3 → EuclideanSpace ℂ (Fin 3)) i = u i
    simp [b, Basis.coe_toOrthonormalBasis]
  let W := takagiMatrix b
  have hAW : A = Wᵀ * Matrix.diagonal (fun i => (s i : ℂ)) * W :=
    takagi_factor_of_basis A b s (fun i => by rw [hb]; exact huE i)
  let r := ‖y 0‖ ^ 2
  have hsum : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 := calc
    _ = ∑ i : Fin 2, ‖y i‖ ^ 2 := (Fin.sum_univ_two _).symm
    _ = ∑ j : Fin 3, ∑ i : Fin 2, ‖y i j‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_comm
    _ = 1 := by simp_rw [hyMass, ← hdx]; exact hd
  have hr : 0 < r := pow_pos (norm_pos_iff.mpr (hyNZ 0)) _
  have hr' : r < 1 := by
    have h := pow_pos (norm_pos_iff.mpr (hyNZ 1)) 2
    dsimp [r]
    linarith
  refine ⟨W, t, r, takagiMatrix_unitary b,
    ⟨ht, unit_dual_bounds_fixed_value A hdual (by intro h; simp [h] at hw) hTw⟩,
    ⟨hr, hr'⟩, hAW, ?_, ?_⟩
  · intro j
    have hmass (i : Fin 2) : ‖y i j‖ ^ 2 = ‖y i‖ ^ 2 * ‖v i j‖ ^ 2 := by
      have hz : y i = ‖y i‖ • v i := by
        change y i = (‖y i‖ : ℝ) • ((‖y i‖⁻¹ : ℝ) • y i)
        rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr (hyNZ i)).ne', one_smul]
      have hzj := congrArg (fun a : EuclideanSpace ℂ (Fin 3) => a j) hz
      change y i j = ‖y i‖ • v i j at hzj
      rw [hzj, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    have h1 : ‖y 1‖ ^ 2 = 1 - r := by dsimp [r]; linarith
    rw [hdx, ← hyMass, Fin.sum_univ_two, hmass, hmass, h1]
    simp [W, hb, u, r]
  · intro hRank
    by_contra htz
    have htzC : (t : ℂ) ≠ 0 := by exact_mod_cast htz
    have hDiag : IsUnit (Matrix.diagonal (fun i => (s i : ℂ))).det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simpa [s] using (isUnit_iff_ne_zero.mpr htzC)
    have hWdet : IsUnit W.det := Matrix.UnitaryGroup.det_isUnit ⟨W, takagiMatrix_unitary b⟩
    have hAdet : IsUnit A.det := by
      rw [hAW, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hWdet.mul hDiag).mul hWdet
    have hrank := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr hAdet)
    simp at hrank
    omega

end WeightedRows


end Tridisk
