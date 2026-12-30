import Tridisk.UniformQuotient.StrictHolomorphicWitness
import Tridisk.UniformQuotient.NilpotentWitnesses
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Ray's witnesses give unbounded strict holomorphic evaluation in dimension at least three -/

open scoped ENNReal

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def appendZeroTuple (T : ContractionTuple 3 H) : ContractionTuple d H where
  operator i := if h : i.val < 3 then T.operator ⟨i.val, h⟩ else 0
  contractive i := by
    split_ifs with h
    · exact T.contractive _
    · simp
  commutes i j := by
    split_ifs
    · exact T.commutes _ _
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _

private theorem evaluate_rename_appendZero (hd : 3 ≤ d) (p : Polynomial 3) (T : ContractionTuple 3 H) :
    evaluate (MvPolynomial.rename (Fin.castLE hd) p) (appendZeroTuple (d := d) T) = evaluate p T := by
  have he : (evaluationHom (appendZeroTuple (d := d) T)).comp (MvPolynomial.rename (Fin.castLE hd)) =
      evaluationHom T := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evaluationHom_X]
    simp [appendZeroTuple, i.isLt]
  simpa only [evaluationHom_eq_evaluate, AlgHom.comp_apply] using
    congrArg (fun f : Polynomial 3 →ₐ[ℂ] Operator H ↦ f p) he

private theorem polydiskNorm_rename_le (hd : 3 ≤ d) (p : Polynomial 3) :
    polydiskNorm (MvPolynomial.rename (Fin.castLE hd) p) ≤ polydiskNorm p := by
  refine iSup_le fun z ↦ ?_
  rw [MvPolynomial.eval_rename]
  let w : ClosedPolydisk 3 := ⟨z.val ∘ Fin.castLE hd, fun i ↦ z.property (Fin.castLE hd i)⟩
  exact le_iSup (fun y : ClosedPolydisk 3 ↦ ENNReal.ofReal ‖MvPolynomial.eval y.val p‖) w

/-- For every evaluation threshold in dimension at least three, a strict commuting tuple
has an evaluation map on the scalar bounded holomorphic unit ball exceeding it. -/
theorem strict_holomorphic_evaluation_unbounded (hd : 3 ≤ d) (C : ℝ) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI := ip
        ∃ (_cs : CompleteSpace H) (T : ContractionTuple d H)
          (hT : ∀ i, ‖T.operator i‖ < 1) (f : BoundedHolomorphic d),
          ‖f‖ ≤ 1 ∧ C < ‖strictEvaluation T hT f‖ := by
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  let D := 12 * Real.exp (3 / 2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((B * D) ^ 2))
  have hn₂ : 2 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast (lt_of_le_of_lt (le_max_left (1 : ℝ) _) hn))
  obtain ⟨p, T, hp, _, hT⟩ := Ray.nilpotent_witness hn₂
  have hlarge : B < Real.sqrt n / D := by
    rw [lt_div_iff₀ hD]
    exact (Real.lt_sqrt (mul_nonneg hB hD.le)).mpr (lt_of_le_of_lt (le_max_right _ _) hn)
  let p' := MvPolynomial.rename (Fin.castLE hd) p
  let T' := appendZeroTuple (d := d) T
  have hSA : ENNReal.ofReal B < schurAglerNorm p' := by
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB).mpr ?_ |>.trans_le
      (evaluation_le_schurAglerNorm p' T')
    rw [evaluate_rename_appendZero]
    exact hlarge.trans_le hT
  obtain ⟨H, ng, ip, cs, S, hS, f, hf, hEval⟩ :=
    exists_strict_holomorphic_unit_witness p' ((polydiskNorm_rename_le hd p).trans hp) hB hSA
  exact ⟨H, ng, ip, cs, S, hS, f, hf, (le_max_left C 0).trans_lt hEval⟩

end
end Tridisk.UniformQuotient

