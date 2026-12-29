import Tridisk.Homogeneous.BalancedPlaneGeometry
import Tridisk.Homogeneous.BalancedPlaneSpectrum
import Tridisk.Homogeneous.SimultaneousSpectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Reduction of the complex symmetric unitary on the balanced plane
to two unit phases in a real orthonormal basis. -/

namespace Tridisk

open scoped Matrix
open Module

private theorem balanced_real_matrix_star {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    (O.map Complex.ofReal)ᴴ = (Oᵀ).map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def]

private theorem balanced_real_matrix_cast_unitary {n : ℕ}
    (O : Matrix (Fin n) (Fin n) ℝ) (hO : O * Oᵀ = 1) :
    O.map Complex.ofReal * (O.map Complex.ofReal)ᴴ = 1 := by
  rw [balanced_real_matrix_star]
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom) hO
  change (O * Oᵀ).map Complex.ofRealHom = (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom at h
  rw [Matrix.map_mul] at h
  simpa using h

private theorem balanced_real_matrix_linear_commute {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (h : Commute A B) :
    Commute A.toEuclideanLin B.toEuclideanLin := by
  change A.toEuclideanLin * B.toEuclideanLin = B.toEuclideanLin * A.toEuclideanLin
  apply LinearMap.ext
  intro x
  apply (WithLp.equiv 2 (Fin n → ℝ)).injective
  change WithLp.equiv 2 _ (A.toEuclideanLin (B.toEuclideanLin x)) =
    WithLp.equiv 2 _ (B.toEuclideanLin (A.toEuclideanLin x))
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply, Matrix.mulVec_mulVec]
  rw [h.eq]

private theorem balanced_real_matrix_hermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) : A.IsHermitian := by
  exact (Matrix.conjTranspose_eq_transpose_of_trivial A).trans h

/-- A complex symmetric unitary on the plane admits a diagonalization
by a real orthogonal matrix, with two unimodular eigenvalues. -/
theorem balanced_symmetric_unitary_real_spectrum
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.IsSymm) (hU : S * Sᴴ = 1) :
    ∃ (O : Matrix (Fin 2) (Fin 2) ℝ) (ζ : Fin 2 → ℂ),
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ j, ‖ζ j‖ = 1) ∧
      S = O.map Complex.ofReal * Matrix.diagonal ζ * (Oᵀ).map Complex.ofReal := by
  let A := S.map Complex.re
  let B := S.map Complex.im
  obtain ⟨hAs, hBs, hAB⟩ := balanced_symmetric_unitary_commutes S hS hU
  have hAl : A.toEuclideanLin.IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp (balanced_real_matrix_hermitian hAs)
  have hBl : B.toEuclideanLin.IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp (balanced_real_matrix_hermitian hBs)
  obtain ⟨b, a, c, hEig⟩ := exists_common_orthonormalBasis A.toEuclideanLin B.toEuclideanLin
    hAl hBl (balanced_real_matrix_linear_commute hAB)
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  let b' := b.reindex e
  let O : Matrix (Fin 2) (Fin 2) ℝ :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix b'.toBasis
  let ar (j : Fin 2) := a (e.symm j)
  let ci (j : Fin 2) := c (e.symm j)
  let ζ (j : Fin 2) : ℂ := ⟨ar j, ci j⟩
  let U := O.map Complex.ofReal
  have hOO' : Oᴴ * O = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b'
  have hOO : Oᵀ * O = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hOO'
  have hOO₂ : O * Oᵀ = 1 := Matrix.mul_eq_one_comm.mp hOO
  have hU₁ : U * Uᴴ = 1 := balanced_real_matrix_cast_unitary O hOO₂
  have hU₂ : Uᴴ * U = 1 := Matrix.mul_eq_one_comm.mp hU₁
  have hcol (i j : Fin 2) : O i j = WithLp.equiv 2 (Fin 2 → ℝ) (b' j) i := rfl
  have hAE (j : Fin 2) : A.toEuclideanLin (b' j) = ar j • b' j := by
    simpa only [b', ar, OrthonormalBasis.reindex_apply] using (hEig (e.symm j)).1
  have hBE (j : Fin 2) : B.toEuclideanLin (b' j) = ci j • b' j := by
    simpa only [b', ci, OrthonormalBasis.reindex_apply] using (hEig (e.symm j)).2
  have hDiag (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
      (hE : ∀ j, M.toEuclideanLin (b' j) = v j • b' j) :
      M * O = O * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (M *ᵥ fun k => O k j) i = O i j * v j
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) =>
      WithLp.equiv 2 (Fin 2 → ℝ) x i) (hE j)
    simpa only [hcol, Matrix.piLp_equiv_toEuclideanLin_apply, WithLp.equiv_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm (v j)] using h
  have hAO := hDiag A ar hAE
  have hBO := hDiag B ci hBE
  have hSU : S * U = U * Matrix.diagonal ζ := by
    ext i j
    rw [Matrix.mul_diagonal]
    apply Complex.ext
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hAO
      change (A * O) i j = (O * Matrix.diagonal ar) i j at h
      rw [Matrix.mul_diagonal] at h
      simpa [U, ζ, A, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] using h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hBO
      change (B * O) i j = (O * Matrix.diagonal ci) i j at h
      rw [Matrix.mul_diagonal] at h
      simpa [U, ζ, B, Matrix.mul_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] using h
  have hD : Uᴴ * S * U = Matrix.diagonal ζ := by
    rw [Matrix.mul_assoc, hSU, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]
  have hDU : Matrix.diagonal ζ * (Matrix.diagonal ζ)ᴴ = 1 := by
    rw [← hD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = Uᴴ * S * (U * Uᴴ) * Sᴴ * U := by noncomm_ring
      _ = 1 := by rw [hU₁, Matrix.mul_one, Matrix.mul_assoc Uᴴ S Sᴴ,
        hU, Matrix.mul_one, hU₂]
  refine ⟨O, ζ, hOO, hOO₂, ?_, ?_⟩
  · intro j
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M j j).re) hDU
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, ← Complex.sq_norm, Matrix.one_apply_eq, Complex.one_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
  · change S = U * Matrix.diagonal ζ * (Oᵀ).map Complex.ofReal
    rw [← balanced_real_matrix_star]
    calc
      S = (S * U) * Uᴴ := by rw [Matrix.mul_assoc, hU₁, Matrix.mul_one]
      _ = _ := by rw [hSU]

/-- Put a balanced weighted unitary form into two real plane coordinates
and normalize its first eigenphase. The two remaining phase parameters
are exactly those used in the balanced-plane scalar tests. -/
private theorem balanced_planeForm_real_spectrum
    (p : Polynomial 3) (phase : Fin 3 → ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hSs : S.IsSymm) (hSu : S * Sᴴ = 1) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
      MvPolynomial.eval (fun j => phase j * z.val j) p =
        (1 / 3 : ℂ) * MvPolynomial.eval (fun j : Fin 2 => Z j.castSucc) (quadraticPolynomial S) +
          ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) :
    ∃ (O : Matrix (Fin 2) (Fin 2) ℝ) (η φ lam : ℂ),
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ‖η‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖lam‖ ≤ 1 ∧
      ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
        let X := ((Oᵀ).map Complex.ofReal) *ᵥ (fun j : Fin 2 => Z j.castSucc)
        MvPolynomial.eval (fun j => phase j * z.val j) p =
          η * ((1 / 3 : ℂ) * (X 0 ^ 2 + φ * X 1 ^ 2) +
            (lam / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) := by
  obtain ⟨O, ζ, hO₁, hO₂, hz, hS⟩ := balanced_symmetric_unitary_real_spectrum S hSs hSu
  let η := ζ 0
  let φ := ζ 1 / η
  let lam := (t : ℂ) / η
  have hη : ‖η‖ = 1 := hz 0
  have hη₀ : η ≠ 0 := by
    intro h
    simp [h] at hη
  have hφ : ‖φ‖ = 1 := by
    change ‖ζ 1 / η‖ = 1
    rw [norm_div, hη, hz 1, div_one]
  have hlam : ‖lam‖ ≤ 1 := by
    change ‖(t : ℂ) / η‖ ≤ 1
    rw [norm_div, hη, div_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  refine ⟨O, η, φ, lam, hO₁, hO₂, hη, hφ, hlam, ?_⟩
  intro z
  let Z := balancedPlaneBasis *ᵥ z.val
  let w (j : Fin 2) := Z j.castSucc
  let M := (Oᵀ).map Complex.ofReal
  have hMt : Mᵀ = O.map Complex.ofReal := by ext i j; rfl
  have hpoly : MvPolynomial.eval w (quadraticPolynomial S) =
      η * (M *ᵥ w) 0 ^ 2 + ζ 1 * (M *ᵥ w) 1 ^ 2 := by
    rw [hS, ← hMt]
    simpa [M, η, Fin.sum_univ_two] using eval_quadratic_congruence M ζ w
  have hp' := hp z
  change MvPolynomial.eval (fun j => phase j * z.val j) p =
    (1 / 3 : ℂ) * MvPolynomial.eval w (quadraticPolynomial S) +
      ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2 at hp'
  change MvPolynomial.eval (fun j => phase j * z.val j) p =
    η * ((1 / 3 : ℂ) * ((M *ᵥ w) 0 ^ 2 + φ * (M *ᵥ w) 1 ^ 2) +
      (lam / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2)
  rw [hp', hpoly]
  have heφ : η * φ = ζ 1 := by
    change η * (ζ 1 / η) = ζ 1
    rw [mul_comm, div_mul_cancel₀ _ hη₀]
  have helam : η * lam = (t : ℂ) := by
    change η * ((t : ℂ) / η) = (t : ℂ)
    rw [mul_comm, div_mul_cancel₀ _ hη₀]
  calc
    _ = (1 / 3 : ℂ) * (η * (M *ᵥ w) 0 ^ 2 + (η * φ) * (M *ᵥ w) 1 ^ 2) +
      (η * lam) / 9 * (z.val 0 + z.val 1 + z.val 2) ^ 2 := by rw [heφ, helam]
    _ = _ := by ring

/-- An orthogonal change of plane basis has the same squared coordinate
forms as a rotation. The possible reflection only changes a sign. -/
theorem balanced_orthogonal_rotation_squares
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : Oᵀ * O = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ∀ w : Fin 2 → ℂ,
      (((Oᵀ).map Complex.ofReal) *ᵥ w) 0 ^ 2 = ((a : ℂ) * w 0 + (b : ℂ) * w 1) ^ 2 ∧
      (((Oᵀ).map Complex.ofReal) *ᵥ w) 1 ^ 2 = (-(b : ℂ) * w 0 + (a : ℂ) * w 1) ^ 2 := by
  let a := O 0 0
  let b := O 1 0
  let c := O 0 1
  let d := O 1 1
  let s := O.det
  have hn : a ^ 2 + b ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hO
    simpa [a, b, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, pow_two] using h
  have hc : a * c + b * d = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hO
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h
  have hs : s = a * d - c * b := Matrix.det_fin_two O
  have hs₂ : s ^ 2 = 1 := by
    have h := congrArg Matrix.det hO
    simpa [s, Matrix.det_mul, Matrix.det_transpose, pow_two] using h
  have hc' : c = -s * b := by linear_combination b * hs + a * hc - c * hn
  have hd' : d = s * a := by linear_combination -a * hs + b * hc - d * hn
  have hsC : ((s : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, hs₂, Complex.ofReal_one]
  refine ⟨a, b, hn, fun w => ⟨?_, ?_⟩⟩
  · simp [a, b, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
  · have h : ((Oᵀ).map Complex.ofReal *ᵥ w) 1 = (s : ℂ) *
        (-(b : ℂ) * w 0 + (a : ℂ) * w 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.map_apply]
      change (c : ℂ) * w 0 + (d : ℂ) * w 1 = _
      rw [hc', hd']
      push_cast
      ring
    rw [h, mul_pow, hsC, one_mul]

/-- Exact rotation-coordinate normal form of the balanced weighted
quadratic, after torus rephasing and removal of one unit output phase. -/
theorem balanced_planeForm_rotation
    (p : Polynomial 3) (phase : Fin 3 → ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hSs : S.IsSymm) (hSu : S * Sᴴ = 1) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
      MvPolynomial.eval (fun j => phase j * z.val j) p =
        (1 / 3 : ℂ) * MvPolynomial.eval (fun j : Fin 2 => Z j.castSucc) (quadraticPolynomial S) +
          ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) :
    ∃ (a b : ℝ) (η φ lam : ℂ),
      a ^ 2 + b ^ 2 = 1 ∧
      ‖η‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖lam‖ ≤ 1 ∧
      ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
        let X₀ := (a : ℂ) * Z 0 + (b : ℂ) * Z 1
        let X₁ := -(b : ℂ) * Z 0 + (a : ℂ) * Z 1
        MvPolynomial.eval (fun j => phase j * z.val j) p =
          η * ((1 / 3 : ℂ) * (X₀ ^ 2 + φ * X₁ ^ 2) +
            (lam / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) := by
  obtain ⟨O, η, φ, lam, hO, _, hη, hφ, hlam, hspec⟩ :=
    balanced_planeForm_real_spectrum p phase S hSs hSu t ht hp
  obtain ⟨a, b, hab, h⟩ := balanced_orthogonal_rotation_squares O hO
  refine ⟨a, b, η, φ, lam, hab, hη, hφ, hlam, ?_⟩
  intro z
  let Z := balancedPlaneBasis *ᵥ z.val
  let w (j : Fin 2) := Z j.castSucc
  have hp' := hspec z
  change MvPolynomial.eval _ p =
    η * ((1 / 3 : ℂ) * ((((Oᵀ).map Complex.ofReal) *ᵥ w) 0 ^ 2 +
      φ * (((Oᵀ).map Complex.ofReal) *ᵥ w) 1 ^ 2) +
      (lam / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) at hp'
  rw [(h w).1, (h w).2] at hp'
  exact hp'

/-- Weighted-input version of the balanced plane rotation formula. -/
theorem balanced_weightedForm_rotation
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (d : Fin 3 → ℝ) (hd : ∀ j, d j = 1 / 3) (hm : ∀ j, ‖W 2 j‖ ^ 2 = 1 / 3)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2) :
    ∃ (phase : Fin 3 → ℂ) (a b : ℝ) (η φ lam : ℂ),
      (∀ j, ‖phase j‖ = 1) ∧ a ^ 2 + b ^ 2 = 1 ∧
      ‖η‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖lam‖ ≤ 1 ∧
      ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
        let X₀ := (a : ℂ) * Z 0 + (b : ℂ) * Z 1
        let X₁ := -(b : ℂ) * Z 0 + (a : ℂ) * Z 1
        MvPolynomial.eval (fun j => phase j * z.val j) p =
          η * ((1 / 3 : ℂ) * (X₀ ^ 2 + φ * X₁ ^ 2) +
            (lam / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2) := by
  obtain ⟨phase, S, hphase, hSs, hSu, hp⟩ :=
    balanced_weightedForm_plane_reduction p W hW d hd hm t hq
  obtain ⟨a, b, η, φ, lam, hab, hη, hφ, hlam, h⟩ :=
    balanced_planeForm_rotation p phase S hSs hSu t ht hp
  exact ⟨phase, a, b, η, φ, lam, hphase, hab, hη, hφ, hlam, h⟩

end Tridisk
