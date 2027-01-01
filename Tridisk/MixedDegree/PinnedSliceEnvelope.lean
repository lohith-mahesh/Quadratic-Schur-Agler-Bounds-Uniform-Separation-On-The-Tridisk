import Tridisk.Foundations.BidiskMatrixInequality
import Tridisk.Foundations.EvaluationHom
import Tridisk.FiniteMoments.FiniteDimensionalTests
import Tridisk.Foundations.SymmetricBlockContraction
import Mathlib.Tactic

/-! A pinned scalar slice majorant yields the normalized symmetric
two-by-two contraction appearing in the operator bound. -/

namespace Tridisk.MixedDegree

open scoped BigOperators

private theorem normalized_slice_quadratic_bound (d b a : ℂ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (ha : ‖a‖ ≤ C)
    (h : ∀ w : ℂ, ‖d + b*w + a*w^2‖ ≤ A+C*‖w‖^2) (u v : ℂ) :
    ‖(d/(A : ℂ))*u^2 + 2*(b/(2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ)))*u*v +
      (a/(C : ℂ))*v^2‖ ≤ ‖u‖^2+‖v‖^2 := by
  let s := Real.sqrt A
  let t := Real.sqrt C
  have hs : 0 < s := Real.sqrt_pos.2 hA
  have ht : 0 < t := Real.sqrt_pos.2 hC
  have hs2 : s^2=A := Real.sq_sqrt hA.le
  have ht2 : t^2=C := Real.sq_sqrt hC.le
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (d/(A : ℂ))*u^2 + 2*(b/(2*(s : ℂ)*(t : ℂ)))*u*v +
      (a/(C : ℂ))*v^2 = d*(u/(s:ℂ))^2+b*(u/(s:ℂ))*(v/(t:ℂ))+a*(v/(t:ℂ))^2 := by
    have hsC : (s:ℂ)^2=(A:ℂ) := by exact_mod_cast hs2
    have htC : (t:ℂ)^2=(C:ℂ) := by exact_mod_cast ht2
    rw [← hsC, ← htC]
    generalize hsx : (s:ℂ) = ss at *
    generalize htx : (t:ℂ) = tt at *
    simp only [div_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  change ‖(d/(A:ℂ))*u^2+2*(b/(2*(s:ℂ)*(t:ℂ)))*u*v+(a/(C:ℂ))*v^2‖ ≤ _
  rw [he]
  let U := u / (s:ℂ)
  let V := v / (t:ℂ)
  change ‖d*U^2+b*U*V+a*V^2‖ ≤ _
  have hU : A*‖U‖^2=‖u‖^2 := by
    dsimp [U]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, ← hs2]
    field_simp
  have hV : C*‖V‖^2=‖v‖^2 := by
    dsimp [V]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_pow, ← ht2]
    field_simp
  rw [← hU, ← hV]
  by_cases hu : U = 0
  · simp only [hu, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero,
      zero_add, norm_zero, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  · have hnorm : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hc : d*U^2+b*U*V+a*V^2 = U^2*(d+b*(V/U)+a*(V/U)^2) := by
      field_simp
      ring
    rw [hc, norm_mul, norm_pow]
    calc
      _ ≤ ‖U‖^2*(A+C*‖V/U‖^2) := mul_le_mul_of_nonneg_left (h (V/U)) (sq_nonneg _)
      _ = _ := by
        have hcancel (r vn : ℝ) (hr : r ≠ 0) :
            r^2*(A+C*(vn/r)^2)=A*r^2+C*vn^2 := by
          field_simp [hr]
        simp only [norm_div]
        exact hcancel _ _ hnorm

/-- Slice majorants imply the scalar matrix estimate, without using a
Takagi-factorization API. -/
theorem normalized_slice_pair_norm_sq_le (d b a : ℂ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (ha : ‖a‖ ≤ C)
    (h : ∀ w : ℂ, ‖d + b*w + a*w^2‖ ≤ A+C*‖w‖^2) (u v : ℂ) :
    ‖(d/(A : ℂ))*u+(b/(2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ)))*v‖^2 +
      ‖(b/(2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ)))*u+(a/(C : ℂ))*v‖^2 ≤
      ‖u‖^2+‖v‖^2 :=
  pair_norm_sq_le_of_symmetric_quadratic (normalized_slice_quadratic_bound d b a A C hA hC ha h) u v


/-- The contractive matrix estimate implies the norm bound for the
pinned quadratic operator expression. -/
theorem norm_pinned_quadratic_le_of_block {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (D B W : Operator E) (a : ℂ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hW : ‖W‖ ≤ 1) (hBW : Commute B W)
    (hmat : ‖hilbertPairBlock
      ((A : ℂ)⁻¹ • D)
      ((2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ))⁻¹ • B)
      ((2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ))⁻¹ • B)
      ((a/(C : ℂ)) • (1 : Operator E))‖ ≤ 1) :
    ‖D+B*W+a • W^2‖ ≤ A+C := by
  let s := Real.sqrt A
  let t := Real.sqrt C
  have hs : 0 < s := Real.sqrt_pos.2 hA
  have ht : 0 < t := Real.sqrt_pos.2 hC
  have hs2 : s^2=A := Real.sq_sqrt hA.le
  have ht2 : t^2=C := Real.sq_sqrt hC.le
  let S : Operator E := (s:ℂ) • 1
  let T : Operator E := (t:ℂ) • W
  let M := hilbertPairBlock
      ((A : ℂ)⁻¹ • D)
      ((2*(s : ℂ)*(t : ℂ))⁻¹ • B)
      ((2*(s : ℂ)*(t : ℂ))⁻¹ • B)
      ((a/(C : ℂ)) • (1 : Operator E))
  let R := hilbertPairRow S T
  let L := hilbertPairColumn S T
  have hS : ‖S‖ ≤ s := by
    dsimp [S]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)) hs.le
  have hT : ‖T‖ ≤ t := by
    dsimp [T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hW ht.le
  have hR : ‖R‖ ≤ Real.sqrt (A+C) := by
    simpa only [R,hs2,ht2] using norm_hilbertPairRow_le S T s t hS hT
  have hL : ‖L‖ ≤ Real.sqrt (A+C) := by
    simpa only [L,hs2,ht2] using norm_hilbertPairColumn_le S T s t hS hT
  have hsa : (s:ℂ)^2=(A:ℂ) := by exact_mod_cast hs2
  have htc : (t:ℂ)^2=(C:ℂ) := by exact_mod_cast ht2
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h₁ : (s:ℂ)*((A:ℂ)⁻¹*(s:ℂ))=1 := by
    rw [←hsa]; field_simp [hs', ht'] <;> ring
  have h₂ : (s:ℂ)*((2*(s:ℂ)*(t:ℂ))⁻¹*(t:ℂ))=1/2 := by
    field_simp [hs', ht'] <;> ring
  have h₃ : (t:ℂ)*((2*(s:ℂ)*(t:ℂ))⁻¹*(s:ℂ))=1/2 := by
    field_simp [hs', ht'] <;> ring
  have h₄ : (t:ℂ)*((a/(C:ℂ))*(t:ℂ))=a := by
    rw [←htc]; field_simp [hs', ht'] <;> ring
  have hf : R.comp (M.comp L) = D+B*W+a • W^2 := by
    ext x
    have hc := DFunLike.congr_fun hBW.eq x
    change B (W x) = W (B x) at hc
    simp only [R,M,L,S,T,ContinuousLinearMap.comp_apply, hilbertPairRow_apply,
      hilbertPairColumn_fst,hilbertPairColumn_snd,hilbertPairBlock_fst,hilbertPairBlock_snd,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply, map_add,map_smul,
      smul_add,smul_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
      pow_two,h₁,h₂,h₃,h₄,one_smul,←hc]
    have h₁' : ((↑s : ℂ) * (↑A : ℂ)⁻¹) * ↑s = 1 := by
      rw [mul_assoc, h₁]
    have h₁'' : (↑s : ℂ) * ((↑s : ℂ) * (↑A : ℂ)⁻¹) = 1 := by
      rw [mul_comm (↑s : ℂ) ((↑A : ℂ)⁻¹), h₁]
    simp only [h₁', h₁'', one_smul]
    simp only [mul_assoc, mul_left_comm, mul_comm] at h₂ h₃ h₄ ⊢
    simp only [h₂, h₃, h₄]
    module
  rw [←hf]
  calc
    _ ≤ ‖R‖ * ‖M.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖M‖ * ‖L‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg R)
    _ ≤ Real.sqrt (A+C) * (1 * Real.sqrt (A+C)) := by
      gcongr
    _ = A+C := by rw [one_mul,←pow_two,Real.sq_sqrt (by positivity)]


/-- Embed a bidisk coefficient polynomial in the first two coordinates. -/
noncomputable def pinnedSlicePolynomial (d b : Polynomial 2) (a : ℂ) : Polynomial 3 :=
  MvPolynomial.rename Fin.castSucc d + MvPolynomial.rename Fin.castSucc b * MvPolynomial.X 2 +
    MvPolynomial.C a * MvPolynomial.X 2 ^ 2

private def pinnedSlicePair {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContractionTuple 3 E) : ContractionTuple 2 E where
  operator i := T.operator i.castSucc
  contractive i := T.contractive i.castSucc
  commutes i j := T.commutes i.castSucc j.castSucc

private theorem eval_rename_pinnedSlicePair {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Polynomial 2) (T : ContractionTuple 3 E) :
    evaluationHom T (MvPolynomial.rename Fin.castSucc p) = evaluationHom (pinnedSlicePair T) p := by
  have he : (evaluationHom T).comp (MvPolynomial.rename Fin.castSucc) =
      evaluationHom (pinnedSlicePair T) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [pinnedSlicePair]
  exact congrArg (fun f : Polynomial 2 →ₐ[ℂ] Operator E => f p) he

private theorem norm_evaluate_pinnedSlice_of_positive_envelope {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ContractionTuple 3 E) (d b : Polynomial 2) (a : ℂ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (ha : ‖a‖ ≤ C)
    (h : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ u : ℂ,
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + a*u^2‖ ≤
        A+C*‖u‖^2) :
    ‖evaluate (pinnedSlicePolynomial d b a) T‖ ≤ A+C := by
  let T₂ := pinnedSlicePair T
  let s : ℂ := 2*(Real.sqrt A : ℂ)*(Real.sqrt C : ℂ)
  let d' := (A:ℂ)⁻¹ • d
  let b' := s⁻¹ • b
  let a' : Polynomial 2 := MvPolynomial.C (a/(C:ℂ))
  have hmat := norm_bidisk_pair_evaluate T₂ d' b' b' a' 1 zero_le_one (by
    intro z w hz hw u v
    simpa [d',b',a',s,div_eq_mul_inv,mul_comm] using
      normalized_slice_pair_norm_sq_le (MvPolynomial.eval ![z,w] d)
        (MvPolynomial.eval ![z,w] b) a A C hA hC ha (h z w hz hw) u v)
  have hmat' :
      ‖hilbertPairBlock ((A:ℂ)⁻¹ • evaluate d T₂) (s⁻¹ • evaluate b T₂)
        (s⁻¹ • evaluate b T₂) ((a/(C:ℂ)) • (1 : Operator E))‖ ≤ 1 := by
    simpa [d',b',a',← evaluationHom_eq_evaluate,← MvPolynomial.algebraMap_eq,
      Algebra.algebraMap_eq_smul_one] using hmat
  let W := T.operator 2
  have hc : Commute (evaluate b T₂) W := by
    have he := (Commute.all (MvPolynomial.rename Fin.castSucc b)
      (MvPolynomial.X 2)).map (evaluationHom T)
    rw [eval_rename_pinnedSlicePair, evaluationHom_X, evaluationHom_eq_evaluate] at he
    exact he
  have hresult := norm_pinned_quadratic_le_of_block (evaluate d T₂) (evaluate b T₂)
    W a A C hA hC (T.contractive 2) hc hmat'
  simpa [pinnedSlicePolynomial, ← evaluationHom_eq_evaluate, eval_rename_pinnedSlicePair,
    ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    T₂,W] using hresult

/-- A scalar all-complex slice majorant bounds the actual Schur–Agler
norm of the corresponding pinned tridisk polynomial. -/
theorem schurAglerNorm_pinnedSlice_le (d b : Polynomial 2) (a : ℂ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : ‖a‖ ≤ C)
    (h : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ u : ℂ,
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + a*u^2‖ ≤
        A+C*‖u‖^2) : schurAglerNorm (pinnedSlicePolynomial d b a) ≤ ENNReal.ofReal (A+C) := by
  apply FiniteMoments.schurAglerNorm_le_of_finiteDimensional_tests
  intro E g hh hf T
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro e he
  have h' : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ u : ℂ,
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + a*u^2‖ ≤
        (A+e/2)+(C+e/2)*‖u‖^2 := by
    intro z w hz hw u
    exact (h z w hz hw u).trans (by nlinarith [mul_nonneg he.le (sq_nonneg ‖u‖)])
  have ht := norm_evaluate_pinnedSlice_of_positive_envelope T d b a
    (A+e/2) (C+e/2) (by linarith) (by linarith) (by linarith) h'
  linarith

end Tridisk.MixedDegree
