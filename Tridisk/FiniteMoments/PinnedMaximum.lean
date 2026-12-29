import Tridisk.FiniteMoments.PinnedGrade
import Tridisk.FiniteMoments.FejerApproximation

/-!
# The pinned upper test

An admissible finite Gram has bounded entries, and the objective has an
attained maximum. Genuine contraction moments give the Schur–Agler bound.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped ENNReal ComplexOrder InnerProductSpace

variable {d N : ℕ} {G : Gram d N}

theorem pinnedGrams_closed : IsClosed {G : Gram d N | IsPinnedGram G} := by
  have heq : {G : Gram d N | IsPinnedGram G} =
      ({G | G.PosSemidef} ∩ {G | G (constantIndex d N) (constantIndex d N) = 1}) ∩
      ⋂ (i : Fin d) (x : {x : Vectors d N // ∀ a : DegreeBall d N, N ≤ degree a.val → x a = 0}),
        {G | gramEnergy G (vectorShift N i x.val) ≤ gramEnergy G x.val} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h => ⟨⟨h.posSemidef, h.unitConstant⟩, fun i x => h.shiftEnergy i x.val x.property⟩,
      fun h => ⟨h.1.1, h.1.2, fun i x hx => h.2 i ⟨x, hx⟩⟩⟩
  rw [heq]
  exact (psd_set_closed.inter (isClosed_eq
    (continuous_id.matrix_elem _ _) continuous_const)).inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_gramEnergy _) (continuous_gramEnergy _))

theorem pinnedBasis_norm_le_one (hG : IsPinnedGram G) (a : DegreeBall d N) :
    ‖pinnedBasis hG a‖ ≤ 1 := by
  classical
  generalize hm : degree a.val = m
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases hz : m = 0
    · have hv : a.val = 0 := by
        have hs : ∑ i, a.val i = 0 := hm.trans hz
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a.val)
          (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)).trans_eq hs)
      have ha : a = constantIndex d N := Subtype.ext hv
      rw [ha]
      exact (pinnedUnit_norm hG).le
    · have hi : ∃ i, 0 < a.val i := by
        by_cases H : ∃ i, 0 < a.val i
        · exact H
        · have hh : a.val = 0 := funext fun i => Nat.eq_zero_of_le_zero
            (Nat.le_of_not_gt (fun hi => H ⟨i, hi⟩))
          rw [hh, degree_zero] at hm
          exact False.elim (hz hm.symm)
      obtain ⟨i, hi⟩ := hi
      let b : Exponent d := fun j => a.val j - coordinate i j
      have hb : b + coordinate i = a.val := by
        funext j
        by_cases hij : j = i
        · subst j
          exact Nat.sub_add_cancel (by simpa [coordinate] using hi)
        · simp [b, coordinate, hij]
      have hd : degree b + 1 = m := by
        rw [← degree_coordinate i, ← degree_add, hb, hm]
      have hN : degree b < N := by have := a.property; omega
      let a' : DegreeBall d N := ⟨b, hN.le⟩
      let x : pinnedGrade hG (degree b) :=
        ⟨pinnedBasis hG a', pinnedBasis_mem_grade hG a' le_rfl⟩
      have hx : ‖x‖ ≤ 1 := ih (degree b) (by omega) a' rfl
      have hy := pinnedShift_basis hG hN i a' le_rfl
      have hstep : degree (a'.val + coordinate i) ≤ N := by
        change degree (b + coordinate i) ≤ N
        rw [hb]
        exact a.property
      have hab : (⟨a'.val + coordinate i, hstep⟩ : DegreeBall d N) = a := Subtype.ext hb
      rw [hab] at hy
      change (pinnedShift hG (degree b) hN i x).val = pinnedBasis hG a at hy
      rw [← hy]
      exact ((pinnedShift hG (degree b) hN i).le_opNorm x).trans
        (mul_le_one₀ (pinnedShift_norm_le hG hN i) (norm_nonneg _) hx)

theorem pinnedGram_entry_norm_le_one (hG : IsPinnedGram G) (a b : DegreeBall d N) :
    ‖G a b‖ ≤ 1 := by
  rw [← pinnedBasis_inner hG a b]
  exact (norm_inner_le_norm (pinnedBasis hG a) (pinnedBasis hG b) (𝕜 := ℂ)).trans
    (mul_le_one₀ (pinnedBasis_norm_le_one hG a) (norm_nonneg _) (pinnedBasis_norm_le_one hG b))

theorem pinnedGrams_compact : IsCompact {G : Gram d N | IsPinnedGram G} := by
  let balls : Set (Gram d N) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hb : IsCompact balls := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  refine hb.of_isClosed_subset pinnedGrams_closed fun G hG => ?_
  apply Set.mem_pi.mpr
  intro a _
  apply Set.mem_pi.mpr
  intro b _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact pinnedGram_entry_norm_le_one hG a b

theorem pinnedGrams_nonempty (d N : ℕ) : {G : Gram d N | IsPinnedGram G}.Nonempty := by
  obtain ⟨G, hG⟩ := feasibleGrams_nonempty d N
  exact ⟨G, hG.isPinned⟩

theorem exists_pinnedEnergy_max (x : Vectors d N) :
    ∃ G : Gram d N, IsPinnedGram G ∧
      ∀ H : Gram d N, IsPinnedGram H → gramEnergy H x ≤ gramEnergy G x := by
  obtain ⟨G, hG, hm⟩ := pinnedGrams_compact.exists_isMaxOn (pinnedGrams_nonempty d N)
    (continuous_gramEnergy x).continuousOn
  exact ⟨G, hG, fun H hH => hm hH⟩

/-- The pinned upper coefficient test at cutoff N. The supremum is attained. -/
noncomputable def pinnedNorm (N : ℕ) (p : Polynomial d) : ℝ≥0∞ :=
  ⨆ G : {G : Gram d N // IsPinnedGram G},
    ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector N p)))

theorem pinnedMoment_le_pinnedNorm (hG : IsPinnedGram G) (p : Polynomial d) :
    ENNReal.ofReal ‖pinnedMomentVector hG p‖ ≤ pinnedNorm N p := by
  unfold pinnedNorm
  refine le_trans ?_ (le_iSup _ ⟨G, hG⟩)
  rw [← pinnedMomentVector_norm_sq hG p, Real.sqrt_sq (norm_nonneg _)]

theorem pinnedNorm_eq_of_attains (hG : IsPinnedGram G) (p : Polynomial d)
    (hmax : ∀ H : Gram d N, IsPinnedGram H →
      gramEnergy H (polynomialVector N p) ≤ gramEnergy G (polynomialVector N p)) :
    pinnedNorm N p = ENNReal.ofReal ‖pinnedMomentVector hG p‖ := by
  apply le_antisymm _ (pinnedMoment_le_pinnedNorm hG p)
  rw [← Real.sqrt_sq (norm_nonneg (pinnedMomentVector hG p)), pinnedMomentVector_norm_sq]
  exact iSup_le fun H => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmax H.val H.property))

theorem pinnedNorm_attains (N : ℕ) (p : Polynomial d) :
    ∃ (G : Gram d N) (hG : IsPinnedGram G),
      pinnedNorm N p = ENNReal.ofReal ‖pinnedMomentVector hG p‖ := by
  obtain ⟨G, hG, hm⟩ := exists_pinnedEnergy_max (polynomialVector N p)
  exact ⟨G, hG, pinnedNorm_eq_of_attains hG p hm⟩

theorem pinnedNorm_ne_top (N : ℕ) (p : Polynomial d) : pinnedNorm N p ≠ ⊤ := by
  obtain ⟨G, hG, hg⟩ := pinnedNorm_attains N p
  rw [hg]
  exact ENNReal.ofReal_ne_top

theorem finiteCoefficientTest_le_pinnedNorm (N : ℕ) (p : Polynomial d) :
    finiteCoefficientTest N p ≤ pinnedNorm N p := by
  refine iSup_le fun G => ?_
  simpa only [← pinnedMomentVector_norm_sq G.property.isPinned p,
    Real.sqrt_sq (norm_nonneg _)] using pinnedMoment_le_pinnedNorm G.property.isPinned p

theorem schurAglerNorm_le_pinnedNorm (p : Polynomial d) (hp : p.totalDegree ≤ N) :
    schurAglerNorm p ≤ pinnedNorm N p := by
  apply sSup_le
  rintro _ ⟨E, g, h, hComplete, T, rfl⟩
  letI := g
  letI := h
  rw [ENNReal.ofReal_le_iff_le_toReal (pinnedNorm_ne_top N p)]
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (evaluate p T)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg
  intro v hv
  change ‖evaluate p T v‖ ≤ (pinnedNorm N p).toReal
  rw [← ENNReal.ofReal_le_iff_le_toReal (pinnedNorm_ne_top N p)]
  let G := orbitGram N T v
  let hG : IsPinnedGram G := orbitGram_isPinned T v hv
  have hsq : ‖pinnedMomentVector hG p‖ ^ 2 = ‖evaluate p T v‖ ^ 2 :=
    (pinnedMomentVector_norm_sq hG p).trans (orbitGram_polynomial_energy_pinned T v p hp)
  have hnorm : ‖evaluate p T v‖ = ‖pinnedMomentVector hG p‖ := by
    nlinarith [norm_nonneg (evaluate p T v), norm_nonneg (pinnedMomentVector hG p)]
  rw [hnorm]
  exact pinnedMoment_le_pinnedNorm hG p

end Tridisk.FiniteMoments
