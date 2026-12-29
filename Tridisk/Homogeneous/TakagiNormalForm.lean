import Tridisk.Foundations.QuadraticRealification
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Real spectral structure of complex symmetric forms

The real block of a complex symmetric quadratic is self-adjoint and
anticommutes with the complex structure. Its eigenvectors pair across signs.
-/

namespace Tridisk

open Matrix Module
open scoped Matrix InnerProductSpace
open ComplexConjugate

variable {d : ℕ}

private def realPartMatrix (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => (A i j).re

private def imagPartMatrix (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => (A i j).im

private theorem quadraticBlock_eq_fromBlocks (A : Matrix (Fin d) (Fin d) ℂ) :
    quadraticBlock A =
      fromBlocks (realPartMatrix A) (-imagPartMatrix A) (-imagPartMatrix A) (-realPartMatrix A) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Multiplication by i, in the split real coordinate order. -/
def complexStructure (d : ℕ) : Matrix (RealGramIndex d) (RealGramIndex d) ℝ :=
  fromBlocks 0 (-1 : Matrix (Fin d) (Fin d) ℝ) 1 0

theorem quadraticBlock_isHermitian (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsSymm) : (quadraticBlock A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h (i j : Fin d) : A i j = A j i := by
    exact (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j i) hA)
  cases i <;> cases j <;> simp [quadraticBlock, h]

theorem complexStructure_transpose : (complexStructure d)ᵀ = -complexStructure d := by
  simp [complexStructure, fromBlocks_neg, fromBlocks_transpose]

theorem complexStructure_sq : complexStructure d * complexStructure d = -1 := by
  rw [complexStructure, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

theorem quadraticBlock_complexStructure_anticommute (A : Matrix (Fin d) (Fin d) ℂ) :
    quadraticBlock A * complexStructure d = -(complexStructure d * quadraticBlock A) := by
  simp [quadraticBlock_eq_fromBlocks, complexStructure, fromBlocks_multiply, fromBlocks_neg]

/-- Split a complex vector into its real and imaginary scalar coordinates. -/
def splitComplex (z : Fin d → ℂ) : RealGramIndex d → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

theorem splitComplex_injective : Function.Injective (splitComplex (d := d)) := by
  intro x y h
  funext i
  exact Complex.ext (congrFun h (Sum.inl i)) (congrFun h (Sum.inr i))

theorem splitComplex_smul (s : ℝ) (z : Fin d → ℂ) :
    splitComplex ((s : ℂ) • z) = s • splitComplex z := by
  funext i
  cases i <;> simp [splitComplex, Complex.mul_re, Complex.mul_im]

theorem quadraticBlock_mulVec_splitComplex (A : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    quadraticBlock A *ᵥ splitComplex z = splitComplex (fun i => conj ((A *ᵥ z) i)) := by
  rw [quadraticBlock_eq_fromBlocks, fromBlocks_mulVec]
  funext i
  cases i <;>
    simp [realPartMatrix, imagPartMatrix, splitComplex, Matrix.mulVec, dotProduct,
      Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_comm] <;> ring

theorem quadraticBlock_eigen_iff_conjugate_mulVec (A : Matrix (Fin d) (Fin d) ℂ)
    (z : Fin d → ℂ) (s : ℝ) :
    quadraticBlock A *ᵥ splitComplex z = s • splitComplex z ↔
      (fun i => conj ((A *ᵥ z) i)) = (s : ℂ) • z := by
  rw [quadraticBlock_mulVec_splitComplex, ← splitComplex_smul]
  exact splitComplex_injective.eq_iff

theorem quadraticBlock_opposite_eigenvector (A : Matrix (Fin d) (Fin d) ℂ)
    (x : RealGramIndex d → ℝ) {s : ℝ} (hx : quadraticBlock A *ᵥ x = s • x) :
    quadraticBlock A *ᵥ (complexStructure d *ᵥ x) =
      (-s) • (complexStructure d *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, quadraticBlock_complexStructure_anticommute,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, neg_smul]

/-- Multiplication by i identifies the eigenspaces at s and -s. -/
noncomputable def quadraticBlock_opposite_eigenspace (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    Module.End.eigenspace (quadraticBlock A).mulVecLin s ≃ₗ[ℝ]
      Module.End.eigenspace (quadraticBlock A).mulVecLin (-s) where
  toFun x := ⟨complexStructure d *ᵥ x.val,
    Module.End.mem_eigenspace_iff.mpr
      (quadraticBlock_opposite_eigenvector A x.val (Module.End.mem_eigenspace_iff.mp x.property))⟩
  invFun x := ⟨-(complexStructure d *ᵥ x.val), by
    apply Module.End.mem_eigenspace_iff.mpr
    change quadraticBlock A *ᵥ (-(complexStructure d *ᵥ x.val)) =
      s • (-(complexStructure d *ᵥ x.val))
    rw [Matrix.mulVec_neg, quadraticBlock_opposite_eigenvector A x.val
      (Module.End.mem_eigenspace_iff.mp x.property), neg_neg, smul_neg]⟩
  left_inv x := Subtype.ext (by
    change -(complexStructure d *ᵥ (complexStructure d *ᵥ x.val)) = x.val
    rw [Matrix.mulVec_mulVec, complexStructure_sq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg])
  right_inv x := Subtype.ext (by
    change complexStructure d *ᵥ (-(complexStructure d *ᵥ x.val)) = x.val
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, complexStructure_sq,
      Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg])
  map_add' x y := by
    apply Subtype.ext
    change complexStructure d *ᵥ (x.val + y.val) =
      complexStructure d *ᵥ x.val + complexStructure d *ᵥ y.val
    exact Matrix.mulVec_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    change complexStructure d *ᵥ (r • x.val) = r • (complexStructure d *ᵥ x.val)
    exact Matrix.mulVec_smul _ _ _

theorem quadraticBlock_opposite_eigenspace_finrank (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    finrank ℝ (Module.End.eigenspace (quadraticBlock A).mulVecLin s) =
      finrank ℝ (Module.End.eigenspace (quadraticBlock A).mulVecLin (-s)) :=
  (quadraticBlock_opposite_eigenspace A s).finrank_eq

section RealSpectralReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

private theorem exists_nonnegative_takagi_vector [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E)
    (hI : ∀ x, T (Complex.I • x) = -(Complex.I • T x))
    (hS : ∀ x y, ⟪T x, y⟫_ℂ = conj ⟪x, T y⟫_ℂ) :
    ∃ (v : E) (s : ℝ), ‖v‖ = 1 ∧ 0 ≤ s ∧ T v = (s : ℂ) • v := by
  have hs : T.IsSymmetric := by
    intro x y
    change (⟪T x, y⟫_ℂ).re = (⟪x, T y⟫_ℂ).re
    rw [hS, Complex.conj_re]
  let i : Fin (finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let v := hs.eigenvectorBasis rfl i
  let s := hs.eigenvalues rfl i
  have hv : ‖v‖ = 1 := (hs.eigenvectorBasis rfl).orthonormal.1 i
  have hT : T v = (s : ℂ) • v := hs.apply_eigenvectorBasis rfl i
  by_cases h : 0 ≤ s
  · exact ⟨v, s, hv, h, hT⟩
  · refine ⟨Complex.I • v, -s, by simp [norm_smul, hv], by linarith, ?_⟩
    rw [hI, hT, smul_smul, Complex.ofReal_neg, smul_smul, neg_mul, neg_smul, mul_comm]

/-- A symmetric complex-antilinear endomorphism admits a complex orthonormal
basis of eigenvectors with nonnegative real eigenvalues. -/
theorem exists_takagi_basis [FiniteDimensional ℂ E] (T : E →ₗ[ℝ] E)
    (hI : ∀ x, T (Complex.I • x) = -(Complex.I • T x))
    (hS : ∀ x y, ⟪T x, y⟫_ℂ = conj ⟪x, T y⟫_ℂ) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (s : Fin (finrank ℂ E) → ℝ),
      (∀ i, 0 ≤ s i) ∧ ∀ i, T (b i) = (s i : ℂ) • b i := by
  classical
  let Good (u : Set E) : Prop :=
    Orthonormal ℂ (Subtype.val : u → E) ∧ ∀ x ∈ u, ∃ s : ℝ, 0 ≤ s ∧ T x = (s : ℂ) • x
  have hchain : ∀ c ⊆ {u | Good u}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {u | Good u}, ∀ a ∈ c, a ⊆ ub := by
    intro c hc hh _
    refine ⟨⋃₀ c, ⟨orthonormal_sUnion_of_directed hh.directedOn
      (fun u hu => (hc hu).1), ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Set.mem_sUnion.mp hx
    exact (hc hu).2 x hxu
  obtain ⟨u, hu⟩ := zorn_subset_nonempty {u | Good u} hchain (∅ : Set E)
    ⟨orthonormal_empty ℂ E, by simp⟩
  have huG : Good u := hu.2.1
  let S := Submodule.span ℂ u
  have hbot : Sᗮ = ⊥ := by
    by_contra hn
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hn
    letI : Nontrivial Sᗮ :=
      ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hInv (x : Sᗮ) : T (x : E) ∈ Sᗮ := by
      apply (S.mem_orthogonal' _).mpr
      have hle : S ≤ LinearMap.ker (innerSL ℂ (T (x : E))).toLinearMap := by
        apply Submodule.span_le.mpr
        intro y hy
        have hxy := (S.mem_orthogonal' _).mp x.property y (Submodule.subset_span hy)
        obtain ⟨t, _, ht⟩ := huG.2 y hy
        change ⟪T (x : E), y⟫_ℂ = 0
        rw [hS, ht, inner_smul_right, hxy, mul_zero, map_zero]
      intro y hy
      exact hle hy
    let T' : Sᗮ →ₗ[ℝ] Sᗮ :=
      { toFun := fun x => ⟨T x, hInv x⟩
        map_add' := fun x y => Subtype.ext (map_add T (x : E) (y : E))
        map_smul' := fun r x => Subtype.ext (map_smul T r (x : E)) }
    obtain ⟨w, t, hw, ht, hTw⟩ := exists_nonnegative_takagi_vector T'
      (fun x => Subtype.ext (hI (x : E))) (fun x y => hS (x : E) (y : E))
    let z : E := w
    have hz : z ∉ u := by
      intro hzu
      have hh := (S.mem_orthogonal' z).mp w.property z (Submodule.subset_span hzu)
      have hzero := inner_self_eq_zero.mp hh
      have hzNorm : ‖z‖ = 1 := hw
      rw [hzero, norm_zero] at hzNorm
      exact zero_ne_one hzNorm
    have hnew : Good (insert z u) := by
      constructor
      · rw [orthonormal_subtype_iff_ite]
        have hOrth := orthonormal_subtype_iff_ite.mp huG.1
        intro x hx y hy
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · simp [inner_self_eq_norm_sq_to_K, show ‖z‖ = 1 from hw]
          · have hne : z ≠ y := fun h => hz (h.symm ▸ hy)
            rw [if_neg hne]
            exact (S.mem_orthogonal' z).mp w.property y (Submodule.subset_span hy)
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · have hne : x ≠ z := fun h => hz (h ▸ hx)
            rw [if_neg hne]
            exact (S.mem_orthogonal z).mp w.property x (Submodule.subset_span hx)
          · exact hOrth x hx y hy
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨t, ht, congrArg Subtype.val hTw⟩
        · exact huG.2 x hx
    have hm : insert z u = u := hu.2.eq_of_ge hnew (Set.subset_insert z u)
    exact hz (hm ▸ Set.mem_insert z u)
  letI : Fintype u := huG.1.linearIndependent.setFinite.fintype
  let b₀ : OrthonormalBasis u ℂ E :=
    OrthonormalBasis.mkOfOrthogonalEqBot huG.1 (by
      simpa only [Subtype.range_coe] using hbot)
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀.toBasis).symm
  let b := b₀.reindex e
  have hb (i : Fin (finrank ℂ E)) : b i = (e.symm i).val := by
    simp [b, b₀, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  have he (i : Fin (finrank ℂ E)) : ∃ t : ℝ, 0 ≤ t ∧ T (b i) = (t : ℂ) • b i := by
    rw [hb]
    exact huG.2 _ (e.symm i).property
  choose s hs hTb using he
  exact ⟨b, s, hs, hTb⟩

private noncomputable def conjugateMatrixOperator (A : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun x := (star (A *ᵥ (x : Fin d → ℂ)) : Fin d → ℂ)
  map_add' x y := by
    change star (A *ᵥ ((x : Fin d → ℂ) + y)) = star (A *ᵥ x) + star (A *ᵥ y)
    rw [Matrix.mulVec_add, star_add]
  map_smul' r x := by
    change star (A *ᵥ ((r : ℂ) • (x : Fin d → ℂ))) = (r : ℂ) • star (A *ᵥ x)
    rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

private theorem conjugateMatrixOperator_anti (A : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    conjugateMatrixOperator A (Complex.I • x) = -(Complex.I • conjugateMatrixOperator A x) := by
  change star (A *ᵥ (Complex.I • (x : Fin d → ℂ))) = -(Complex.I • star (A *ᵥ x))
  rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_I, neg_smul]

private theorem conjugateMatrixOperator_symm (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪conjugateMatrixOperator A x, y⟫_ℂ = conj ⟪x, conjugateMatrixOperator A y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change (y : Fin d → ℂ) ⬝ᵥ star (star (A *ᵥ x)) =
    star (star (A *ᵥ y) ⬝ᵥ star (x : Fin d → ℂ))
  rw [star_star, ← star_dotProduct_star, star_star, star_star]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

/-- Autonne–Takagi factorization of a complex symmetric matrix. -/
theorem exists_autonne_takagi (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → ℝ),
      W ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (∀ i, 0 ≤ s i) ∧
      A = Wᵀ * Matrix.diagonal (fun i => (s i : ℂ)) * W := by
  obtain ⟨b₀, s₀, hs₀, h₀⟩ := exists_takagi_basis (conjugateMatrixOperator A)
    (conjugateMatrixOperator_anti A) (conjugateMatrixOperator_symm A hA)
  let e : Fin (finrank ℂ (EuclideanSpace ℂ (Fin d))) ≃ Fin d :=
    finCongr (by simp [finrank_euclideanSpace])
  let b := b₀.reindex e
  let s i := s₀ (e.symm i)
  have hb (j : Fin d) : conjugateMatrixOperator A (b j) = (s j : ℂ) • b j := by
    simpa [b, s] using h₀ (e.symm j)
  let Q := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis
  have hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hQentry (i j : Fin d) : Q i j = b j i := rfl
  let W := Qᴴ
  have hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change star Q * star (star Q) = 1
    rw [star_star]
    exact (Matrix.mem_unitaryGroup_iff').mp hQ
  refine ⟨W, s, hW, fun i => hs₀ (e.symm i), ?_⟩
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
    _ = _ := by rw [hM]

end RealSpectralReduction

end Tridisk
