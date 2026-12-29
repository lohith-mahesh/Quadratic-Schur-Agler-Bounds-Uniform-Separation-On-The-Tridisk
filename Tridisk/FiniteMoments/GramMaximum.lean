import Tridisk.FiniteMoments.OrbitGram
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Attainment of the finite coefficient test

The unit-normalized feasible Grams form a nonempty compact set; hence their
continuous quadratic objective attains a maximum.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder

variable {d N : ℕ} {G : Gram d N}

private theorem continuous_gramForm (x : Vectors d N) :
    Continuous fun G : Gram d N => star x ⬝ᵥ G *ᵥ x :=
  continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)

private theorem psd_set_closed : IsClosed {G : Gram d N | G.PosSemidef} := by
  have heq : {G : Gram d N | G.PosSemidef} =
      {G | Gᴴ = G} ∩ ⋂ x : Vectors d N, {G | 0 ≤ star x ⬝ᵥ G *ᵥ x} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [heq]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => ?_)
  have hz : IsClosed {z : ℂ | 0 ≤ z} := by
    simp only [Complex.nonneg_iff, Set.setOf_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  exact hz.preimage (continuous_gramForm x)

theorem feasibleGrams_closed : IsClosed {G : Gram d N | IsFeasibleGram G} := by
  have heq : {G : Gram d N | IsFeasibleGram G} =
      ({G | G.PosSemidef} ∩ {G | G (constantIndex d N) (constantIndex d N) = 1}) ∩
      ⋂ i : Fin d, {G | (G - (shiftMatrix N i)ᴴ * G * shiftMatrix N i).PosSemidef} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.posSemidef, h.unitConstant⟩, h.shiftDefect⟩,
      fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [heq]
  refine (psd_set_closed.inter (isClosed_eq
    (continuous_id.matrix_elem _ _) continuous_const)).inter (isClosed_iInter fun i => ?_)
  exact psd_set_closed.preimage (continuous_id.sub
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))

theorem feasibleGram_entry_norm_le_one (hG : IsFeasibleGram G) (a b : DegreeBall d N) :
    ‖G a b‖ ≤ 1 := by
  classical
  let x : GramHilbert hG.posSemidef := Submodule.Quotient.mk (Pi.single a 1)
  let y : GramHilbert hG.posSemidef := Submodule.Quotient.mk (Pi.single b 1)
  have hxy : @inner ℂ (GramHilbert hG.posSemidef) _ x y = G a b := by
    rw [show @inner ℂ (GramHilbert hG.posSemidef) _ x y =
      star (Pi.single a (1 : ℂ)) ⬝ᵥ G *ᵥ Pi.single b (1 : ℂ) from
        gramHilbert_inner_mk hG.posSemidef _ _]
    simp [← Pi.single_star, Matrix.mulVec_single_one, single_one_dotProduct]
  rw [← hxy]
  exact (norm_inner_le_norm x y (𝕜 := ℂ)).trans
    (mul_le_one₀ (gramBasisNorm_le_one hG a) (norm_nonneg _) (gramBasisNorm_le_one hG b))

theorem feasibleGrams_compact : IsCompact {G : Gram d N | IsFeasibleGram G} := by
  let balls : Set (Gram d N) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hb : IsCompact balls := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  refine hb.of_isClosed_subset feasibleGrams_closed fun G hG => ?_
  apply Set.mem_pi.mpr
  intro a _
  apply Set.mem_pi.mpr
  intro b _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact feasibleGram_entry_norm_le_one hG a b

private noncomputable def zeroTuple (d : ℕ) : ContractionTuple d ℂ where
  operator _ := 0
  contractive _ := by simp
  commutes _ _ := by rfl

theorem feasibleGrams_nonempty (d N : ℕ) : {G : Gram d N | IsFeasibleGram G}.Nonempty := by
  have hz : JointlyNilpotent (zeroTuple d) N := by
    intro w hw
    cases w with
    | nil => simp at hw
    | cons i w => simp [zeroTuple]
  exact ⟨orbitGram N (zeroTuple d) 1,
    orbitGram_feasible (zeroTuple d) 1 norm_one ((jointlyNilpotent_iff _).mp hz)⟩

theorem continuous_gramEnergy (x : Vectors d N) :
    Continuous fun G : Gram d N => gramEnergy G x :=
  Complex.continuous_re.comp (continuous_gramForm x)

theorem exists_gramEnergy_max (x : Vectors d N) :
    ∃ G : Gram d N, IsFeasibleGram G ∧
      ∀ H : Gram d N, IsFeasibleGram H → gramEnergy H x ≤ gramEnergy G x := by
  obtain ⟨G, hG, hm⟩ := feasibleGrams_compact.exists_isMaxOn (feasibleGrams_nonempty d N)
    (continuous_gramEnergy x).continuousOn
  exact ⟨G, hG, fun H hH => hm hH⟩

/-- The finite coefficient optimum equals the largest norm among all tuples
jointly nilpotent at the cutoff, and the Gram realization attains it. -/
theorem nilpotent_norm_max (N : ℕ) (p : Polynomial d) :
    ∃ (G : Gram d N) (hG : IsFeasibleGram G),
      (∀ H : Gram d N, IsFeasibleGram H →
        gramEnergy H (polynomialVector N p) ≤ gramEnergy G (polynomialVector N p)) ∧
      ‖evaluate p (gramTuple hG)‖ = Real.sqrt (gramEnergy G (polynomialVector N p)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (T : ContractionTuple d E), JointlyNilpotent T N →
        ‖evaluate p T‖ ≤ Real.sqrt (gramEnergy G (polynomialVector N p))) := by
  obtain ⟨G, hG, hMax⟩ := exists_gramEnergy_max (polynomialVector N p)
  let B := Real.sqrt (gramEnergy G (polynomialVector N p))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hUpper (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (T : ContractionTuple d E) (hT : JointlyNilpotent T N) : ‖evaluate p T‖ ≤ B := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (evaluate p T)]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro v hv
    change ‖evaluate p T v‖ ≤ B
    obtain ⟨H, hH, hE⟩ := exists_feasibleGram_of_nilpotent T v hv hT p
    rw [← Real.sqrt_sq (norm_nonneg (evaluate p T v)), ← hE]
    exact Real.sqrt_le_sqrt (hMax H hH)
  refine ⟨G, hG, hMax, le_antisymm (hUpper _ (gramTuple hG) (hilbertWord_eq_zero hG)) ?_, hUpper⟩
  change B ≤ ‖evaluate p (gramTuple hG)‖
  rw [show B = ‖evaluate p (gramTuple hG) (gramUnit hG)‖ by
    dsimp only [B]
    rw [← evaluate_gramUnit_norm_sq hG p, Real.sqrt_sq (norm_nonneg _)]]
  simpa only [gramUnit_norm, mul_one] using
    (evaluate p (gramTuple hG)).le_opNorm (gramUnit hG)

end Tridisk.FiniteMoments
