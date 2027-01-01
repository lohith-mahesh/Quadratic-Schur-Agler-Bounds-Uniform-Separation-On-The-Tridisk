import Tridisk.Foundations.DilationCompression
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two-by-two operators on a Hilbert direct sum, with explicit norm bounds. -/

namespace Tridisk

open scoped InnerProductSpace

abbrev HilbertPair (E : Type) := WithLp 2 (E × E)

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def hilbertPairMap (P : E →L[ℂ] F) : HilbertPair E →L[ℂ] HilbertPair F :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ F F).symm.toContinuousLinearMap.comp
    ((P.prodMap P).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap)

@[simp] theorem hilbertPairMap_fst (P : E →L[ℂ] F) (x : HilbertPair E) :
    (hilbertPairMap P x).fst = P x.fst := rfl

@[simp] theorem hilbertPairMap_snd (P : E →L[ℂ] F) (x : HilbertPair E) :
    (hilbertPairMap P x).snd = P x.snd := rfl

theorem norm_hilbertPairMap_le (P : E →L[ℂ] F) : ‖hilbertPairMap P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, hilbertPairMap_fst, hilbertPairMap_snd, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, mul_add]
  exact add_le_add
    (by simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x.fst) 2)
    (by simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x.snd) 2)

theorem norm_hilbertPairMap_apply_of_isometry (P : E →L[ℂ] F)
    (hP : ∀ x, ‖P x‖ = ‖x‖) (x : HilbertPair E) : ‖hilbertPairMap P x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [WithLp.prod_norm_sq_eq_of_L2, hP]

def hilbertPairBlock (A B C D : Operator E) : Operator (HilbertPair E) :=
  let P := WithLp.prodContinuousLinearEquiv 2 ℂ E E
  let l := A.comp (ContinuousLinearMap.fst ℂ E E) + B.comp (ContinuousLinearMap.snd ℂ E E)
  let r := C.comp (ContinuousLinearMap.fst ℂ E E) + D.comp (ContinuousLinearMap.snd ℂ E E)
  P.symm.toContinuousLinearMap.comp ((l.prod r).comp P.toContinuousLinearMap)

@[simp] theorem hilbertPairBlock_fst (A B C D : Operator E) (x : HilbertPair E) :
    (hilbertPairBlock A B C D x).fst = A x.fst + B x.snd := rfl

@[simp] theorem hilbertPairBlock_snd (A B C D : Operator E) (x : HilbertPair E) :
    (hilbertPairBlock A B C D x).snd = C x.fst + D x.snd := rfl

theorem hilbertPairBlock_mul_pairMap (A B C D P : Operator E)
    (hA : Commute A P) (hB : Commute B P) (hC : Commute C P) (hD : Commute D P) :
    Commute (hilbertPairBlock A B C D) (hilbertPairMap P) := by
  have hc {Q : Operator E} (h : Commute Q P) (x : E) : Q (P x) = P (Q x) :=
    DFunLike.congr_fun h.eq x
  change hilbertPairBlock A B C D * hilbertPairMap P = hilbertPairMap P * hilbertPairBlock A B C D
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  apply Prod.ext <;>
    simp [ContinuousLinearMap.mul_apply, hc hA, hc hB, hc hC, hc hD, map_add]

def hilbertPairScalarBlock (a b c d : ℂ) : Operator (HilbertPair E) :=
  hilbertPairBlock (a • 1) (b • 1) (c • 1) (d • 1)

@[simp] theorem hilbertPairScalarBlock_fst (a b c d : ℂ) (x : HilbertPair E) :
    (hilbertPairScalarBlock a b c d x).fst = a • x.fst + b • x.snd := by
  simp [hilbertPairScalarBlock, ContinuousLinearMap.one_apply]

@[simp] theorem hilbertPairScalarBlock_snd (a b c d : ℂ) (x : HilbertPair E) :
    (hilbertPairScalarBlock a b c d x).snd = c • x.fst + d • x.snd := by
  simp [hilbertPairScalarBlock, ContinuousLinearMap.one_apply]

/-- A scalar two-by-two norm inequality acts with the same bound on two
copies of an arbitrary Hilbert space. Only the two input vectors are needed
in the finite orthonormal expansion. -/
theorem norm_hilbertPairScalarBlock_le (a b c d : ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u v : ℂ,
      ‖a * u + b * v‖ ^ 2 + ‖c * u + d * v‖ ^ 2 ≤ K ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    ‖(hilbertPairScalarBlock a b c d : Operator (HilbertPair E))‖ ≤ K := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2, hilbertPairScalarBlock_fst,
    hilbertPairScalarBlock_snd, mul_pow]
  let U := Submodule.span ℂ ({x.fst, x.snd} : Set E)
  letI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (by
    exact (Set.finite_singleton x.snd).insert x.fst)
  let u : U := ⟨x.fst, Submodule.subset_span (by simp)⟩
  let v : U := ⟨x.snd, Submodule.subset_span (by simp)⟩
  let f := stdOrthonormalBasis ℂ U
  change ‖a • u + b • v‖ ^ 2 + ‖c • u + d • v‖ ^ 2 ≤
    K ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [← f.sum_sq_norm_inner (a • u + b • v), ← f.sum_sq_norm_inner (c • u + d • v),
    ← f.sum_sq_norm_inner u, ← f.sum_sq_norm_inner v, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [inner_add_right, inner_smul_right] using h (⟪f j, u⟫_ℂ) (⟪f j, v⟫_ℂ)

theorem hilbertPairMap_pow_apply_fst (P : Operator E) (n : ℕ) (x : HilbertPair E) :
    (((hilbertPairMap P) ^ n) x).fst = (P ^ n) x.fst := by
  induction n generalizing x with
  | zero => simp [ContinuousLinearMap.one_apply]
  | succ n ih => simp [pow_succ, ContinuousLinearMap.mul_apply, ih]

theorem hilbertPairMap_pow_apply_snd (P : Operator E) (n : ℕ) (x : HilbertPair E) :
    (((hilbertPairMap P) ^ n) x).snd = (P ^ n) x.snd := by
  induction n generalizing x with
  | zero => simp [ContinuousLinearMap.one_apply]
  | succ n ih => simp [pow_succ, ContinuousLinearMap.mul_apply, ih]

theorem hilbertPairMap_commute (P Q : Operator E) (h : Commute P Q) :
    Commute (hilbertPairMap P) (hilbertPairMap Q) := by
  have he (x : E) : P (Q x) = Q (P x) := DFunLike.congr_fun h.eq x
  change hilbertPairMap P * hilbertPairMap Q = hilbertPairMap Q * hilbertPairMap P
  ext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  apply Prod.ext <;> simp [ContinuousLinearMap.mul_apply, he]

/-- The column used in a pinned quadratic slice factorization. -/
def hilbertPairColumn (S T : Operator E) : E →L[ℂ] HilbertPair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp (S.prod T)

/-- The row used in a pinned quadratic slice factorization. -/
def hilbertPairRow (S T : Operator E) : HilbertPair E →L[ℂ] E :=
  S.comp hilbertFirst +
    T.comp ((ContinuousLinearMap.snd ℂ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap)

@[simp] theorem hilbertPairColumn_fst (S T : Operator E) (x : E) :
    (hilbertPairColumn S T x).fst = S x := rfl

@[simp] theorem hilbertPairColumn_snd (S T : Operator E) (x : E) :
    (hilbertPairColumn S T x).snd = T x := rfl

@[simp] theorem hilbertPairRow_apply (S T : Operator E) (x : HilbertPair E) :
    hilbertPairRow S T x = S x.fst + T x.snd := rfl

theorem norm_hilbertPairColumn_le (S T : Operator E) (s t : ℝ)
    (hs : ‖S‖ ≤ s) (ht : ‖T‖ ≤ t) :
    ‖hilbertPairColumn S T‖ ≤ Real.sqrt (s^2+t^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hs0 := (norm_nonneg S).trans hs
  have ht0 := (norm_nonneg T).trans ht
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, hilbertPairColumn_fst, hilbertPairColumn_snd,
    mul_pow, Real.sq_sqrt (by positivity), add_mul]
  have hS := (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hT := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact add_le_add
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hS 2)
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hT 2)

theorem norm_hilbertPairRow_le (S T : Operator E) (s t : ℝ)
    (hs : ‖S‖ ≤ s) (ht : ‖T‖ ≤ t) :
    ‖hilbertPairRow S T‖ ≤ Real.sqrt (s^2+t^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hs0 := (norm_nonneg S).trans hs
  have ht0 := (norm_nonneg T).trans ht
  rw [hilbertPairRow_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))).trans ?_)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg (s * ‖x.snd‖ - t * ‖x.fst‖)]

end

end Tridisk
