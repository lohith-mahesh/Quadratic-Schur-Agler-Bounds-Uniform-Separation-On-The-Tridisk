import Tridisk.RealGraded.HilbertGradedEvaluation

/-! The complete norm bound extends through the finite chart of each test vector. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm

noncomputable section

variable {E a : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype a]

/-- The finite matrix norm bound on every real coordinate realization of the
joint Gram implies the same complete bound on the arbitrary Hilbert model. -/
theorem hilbertGradedEval_norm_le [DecidableEq a] (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ (n : ℕ) (U V : Fin 3 → Fin n → ℝ),
      (∀ i j : Fin 3 ⊕ Fin 3,
        (∑ k, Sum.elim U V i k * Sum.elim U V j k) =
        (@inner ℂ E _ (Sum.elim u v i) (Sum.elim u v j)).re) →
      ‖gradedEval p (fun i k => (U i k : ℂ)) (fun i k => (V i k : ℂ))‖ ≤ B)
    (x : HilbertMatrixGrade a E) :
    ‖hilbertMatrixCoord.symm
      (hilbertGradedEval p u v (hilbertMatrixCoord x))‖ ≤ B * ‖x‖ := by
  let x' : a → HilbertGrade E := hilbertMatrixCoord x
  have hs (j : a) := F.split (x' j).2.1
  choose y hy z hz hx using hs
  let family : (Fin 3 ⊕ Fin 3) ⊕ (a ⊕ a) → E := Sum.elim (Sum.elim u v) (Sum.elim y z)
  have hf (j : (Fin 3 ⊕ Fin 3) ⊕ (a ⊕ a)) : family j ∈ F.realSpace := by
    rcases j with (j | j) | (j | j)
    · exact hu j
    · exact hv j
    · exact hy j
    · exact hz j
  obtain ⟨n, b, c, hb, hc⟩ := F.exists_realChart family hf
  let U (i : Fin 3) := c (.inl (.inl i))
  let V (i : Fin 3) := c (.inl (.inr i))
  have hUV (i : Fin 3 ⊕ Fin 3) :
      middleCoordinates b (fun k => Sum.elim U V i k) = Sum.elim u v i := by
    rcases i with i | i
    · exact hc (.inl (.inl i))
    · exact hc (.inl (.inr i))
  have hU (i : Fin 3) : middleCoordinates b (fun k => U i k) = u i := hUV (.inl i)
  have hV (i : Fin 3) : middleCoordinates b (fun k => V i k) = v i := hUV (.inr i)
  have hGram (i j : Fin 3 ⊕ Fin 3) :
      (∑ k, Sum.elim U V i k * Sum.elim U V j k) =
      (@inner ℂ E _ (Sum.elim u v i) (Sum.elim u v j)).re := by
    rw [← hUV i, ← hUV j, middleCoordinates_inner hb, Complex.re_sum]
    simp [Complex.mul_re]
  let X (k : a × Grade (Fin n)) : ℂ :=
    match k.2 with
    | .inl _ => (x' k.1).1
    | .inr (.inl j) => (c (.inr (.inl k.1)) j : ℂ) + Complex.I * c (.inr (.inr k.1)) j
    | .inr (.inr _) => (x' k.1).2.2
  have hX (j : a) : liftRealGrade b (fun g => X (j,g)) = x' j := by
    have hy' := hc (.inr (.inl j))
    have hz' := hc (.inr (.inr j))
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (∑ k, ((c (.inr (.inl j)) k : ℂ) + Complex.I * c (.inr (.inr j)) k) • b k) =
      (x' j).2.1
    calc
      _ = (∑ k, (c (.inr (.inl j)) k : ℂ) • b k) +
          Complex.I • ∑ k, (c (.inr (.inr j)) k : ℂ) • b k := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [add_smul, smul_smul]
      _ = _ := by rw [hy', hz']; exact (hx j).symm
  have hInput (j : a) : ‖x j‖ ^ 2 = ∑ g : Grade (Fin n), ‖X (j,g)‖ ^ 2 := by
    have hh := liftRealGrade_norm_sq hb (fun g => X (j,g))
    rw [hX] at hh
    have hxj : hilbertGradeCoord.symm (x' j) = x j := by
      change hilbertGradeCoord.symm (hilbertGradeCoord (x j)) = _
      simp
    rwa [hxj] at hh
  let A := gradedEval p (fun i k => (U i k : ℂ)) (fun i k => (V i k : ℂ))
  let Y : HilbertMatrixGrade a E :=
    hilbertMatrixCoord.symm (hilbertGradedEval p u v (hilbertMatrixCoord x))
  have hOutput (i : a) : ‖Y i‖ ^ 2 = ∑ g : Grade (Fin n), ‖(A *ᵥ X) (i,g)‖ ^ 2 := by
    have hL := hilbertGradedEval_lift hb p U V X i
    rw [show (fun i => middleCoordinates b (fun k => (U i k : ℂ))) = u from funext hU,
      show (fun i => middleCoordinates b (fun k => (V i k : ℂ))) = v from funext hV,
      show (fun j => liftRealGrade b (fun g => X (j,g))) = x' from funext hX] at hL
    have hY : hilbertGradeCoord (Y i) = hilbertGradedEval p u v x' i := by
      change hilbertMatrixCoord (hilbertMatrixCoord.symm (hilbertGradedEval p u v x')) i = _
      exact congrFun (hilbertMatrixCoord.apply_symm_apply (hilbertGradedEval p u v x')) i
    have hh := liftRealGrade_norm_sq hb (fun g => (A *ᵥ X) (i,g))
    change hilbertGradedEval p u v x' i = liftRealGrade b (fun g => (A *ᵥ X) (i,g)) at hL
    rw [← hL, ← hY, LinearEquiv.symm_apply_apply] at hh
    exact hh
  change ‖Y‖ ≤ B * ‖x‖
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hB (norm_nonneg x))
  rw [← pow_two, ← pow_two, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [hOutput, hInput]
  rw [← Fintype.sum_prod_type (f := fun k : a × Grade (Fin n) => ‖(A *ᵥ X) k‖ ^ 2),
    ← Fintype.sum_prod_type (f := fun k : a × Grade (Fin n) => ‖X k‖ ^ 2)]
  exact sum_mulVec_sq_le A X (hfinite n U V hGram)

set_option maxHeartbeats 600000 in
/-- The continuous polynomial operator for the arbitrary Hilbert model, with
the same norm comparison as in every finite real coordinate chart. -/
theorem exists_hilbertGradedOperator [DecidableEq a] (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ (n : ℕ) (U V : Fin 3 → Fin n → ℝ),
      (∀ i j : Fin 3 ⊕ Fin 3,
        (∑ k, Sum.elim U V i k * Sum.elim U V j k) =
        (@inner ℂ E _ (Sum.elim u v i) (Sum.elim u v j)).re) →
      ‖gradedEval p (fun i k => (U i k : ℂ)) (fun i k => (V i k : ℂ))‖ ≤ B) :
    ∃ A : HilbertMatrixGrade a E →L[ℂ] HilbertMatrixGrade a E,
      (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u v (hilbertMatrixCoord x)) ∧ ‖A‖ ≤ B := by
  let J : HilbertMatrixGrade a E ≃ₗ[ℂ] (a → HilbertGrade E) := hilbertMatrixCoord
  let L : HilbertMatrixGrade a E →ₗ[ℂ] HilbertMatrixGrade a E :=
    J.symm.toLinearMap.comp ((hilbertGradedEval p u v).comp J.toLinearMap)
  have hL (x : HilbertMatrixGrade a E) : ‖L x‖ ≤ B * ‖x‖ := by
    change ‖hilbertMatrixCoord.symm (hilbertGradedEval p u v (hilbertMatrixCoord x))‖ ≤ B * ‖x‖
    exact hilbertGradedEval_norm_le F p u v hu hv hB hfinite x
  refine ⟨L.mkContinuous B hL, ?_, LinearMap.mkContinuous_norm_le L hB hL⟩
  intro x
  change J (J.symm (hilbertGradedEval p u v (J x))) = _
  exact J.apply_symm_apply _

end

end Tridisk.RealGraded
