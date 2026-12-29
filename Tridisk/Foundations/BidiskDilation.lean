import Tridisk.Foundations.Norms
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Andô defect-space data

This constructs the finite-dimensional unitary that relates the two joint
defect maps of a pair of commuting contractions.
-/

namespace Tridisk

open Filter
open scoped InnerProductSpace Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Equal pointwise norms of two linear maps into the same finite-dimensional
Hilbert space produce a unitary intertwining the two maps. -/
theorem exists_unitary_of_equal_norm [FiniteDimensional ℂ F] (X Y : E →ₗ[ℂ] F)
    (h : ∀ x, ‖X x‖ = ‖Y x‖) :
    ∃ U : F ≃ₗᵢ[ℂ] F, ∀ x, U (X x) = Y x := by
  have hk : LinearMap.ker X ≤ LinearMap.ker Y := by
    intro x hx
    have hx' : X x = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    rw [← h x, hx', norm_zero]
  let L := ((LinearMap.ker X).liftQ Y hk).comp X.quotKerEquivRange.symm.toLinearMap
  have hL (x : E) : L (X.quotKerEquivRange (Submodule.Quotient.mk x)) = Y x := by
    simp [L, Submodule.liftQ_apply]
  let V : LinearMap.range X →ₗᵢ[ℂ] F :=
    { toLinearMap := L
      norm_map' := by
        intro z
        obtain ⟨x, hx⟩ := (LinearMap.ker X).mkQ_surjective (X.quotKerEquivRange.symm z)
        rw [Submodule.mkQ_apply] at hx
        have hz := congrArg X.quotKerEquivRange hx
        rw [LinearEquiv.apply_symm_apply] at hz
        rw [← hz, hL, ← h x]
        exact congrArg norm (X.quotKerEquivRange_apply_mk x).symm }
  let U := LinearIsometryEquiv.ofSurjective V.extend
    (LinearMap.injective_iff_surjective.mp V.extend.injective)
  refine ⟨U, fun x => ?_⟩
  have hx := X.quotKerEquivRange_apply_mk x
  change V.extend (X x) = Y x
  rw [← hx, LinearIsometry.extend_apply]
  exact hL x

private theorem complex_inner_self_re (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- A contraction on a Hilbert space admits a defect operator with the squared
norm identity used in Andô's construction. -/
theorem exists_contraction_defect [CompleteSpace E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) :
    ∃ D : E →L[ℂ] E, ∀ x, ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
  have hpos : (1 - star A * A).IsPositive := by
    refine ⟨(show IsSelfAdjoint (1 : E →L[ℂ] E) by simp).sub (IsSelfAdjoint.star_mul_self A), ?_⟩
    intro x
    change 0 ≤ (⟪(1 - star A * A) x, x⟫_ℂ).re
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      Complex.sub_re, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, complex_inner_self_re, complex_inner_self_re]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using (A.le_of_opNorm_le hA x)) _)
  obtain ⟨D, hself, _, hD⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_spectrumRestricts hpos.1 hpos.spectrumRestricts
  refine ⟨D, fun x => ?_⟩
  have hsq : star D * D = 1 - star A * A := by
    rw [hself.star_eq, ← pow_two, hD]
  calc
    ‖D x‖ ^ 2 = (⟪(star D * D) x, x⟫_ℂ).re := by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, complex_inner_self_re]
    _ = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
      rw [hsq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
        Complex.sub_re, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, complex_inner_self_re, complex_inner_self_re]

/-- The Hilbert space carrying the two joint defect maps. -/
abbrev BidiskDefectSpace (E : Type*) := WithLp 2 (E × E)

/-- The conjunction of squared defect identities and the unitary that exchanges
the two ordered defect vectors. -/
structure BidiskDefectData (A B : E →L[ℂ] E) where
  defectA : E →L[ℂ] E
  defectB : E →L[ℂ] E
  norm_defectA : ∀ x, ‖defectA x‖ ^ 2 = ‖x‖ ^ 2 - ‖A x‖ ^ 2
  norm_defectB : ∀ x, ‖defectB x‖ ^ 2 = ‖x‖ ^ 2 - ‖B x‖ ^ 2
  unitary : BidiskDefectSpace E ≃ₗᵢ[ℂ] BidiskDefectSpace E
  unitary_joint_defect : ∀ x : E,
    unitary (defectA (B x), defectB x) = (defectA x, defectB (A x))

/-- A commuting pair of contractions on a finite-dimensional complex Hilbert
space has the unitary joint defect data in Andô's construction. -/
theorem nonempty_bidisk_defectData [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hAB : Commute A B) :
    Nonempty (BidiskDefectData A B) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨DA, hDA⟩ := exists_contraction_defect A hA
  obtain ⟨DB, hDB⟩ := exists_contraction_defect B hB
  let P := (WithLp.linearEquiv 2 ℂ (E × E)).symm.toLinearMap
  let X := P.comp ((DA.toLinearMap.comp B.toLinearMap).prod DB.toLinearMap)
  let Y := P.comp (DA.toLinearMap.prod (DB.toLinearMap.comp A.toLinearMap))
  have hxy (x : E) : ‖X x‖ = ‖Y x‖ := by
    have hs : ‖X x‖ ^ 2 = ‖Y x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have hcomm : A (B x) = B (A x) := DFunLike.congr_fun hAB.eq x
      change ‖DA (B x)‖ ^ 2 + ‖DB x‖ ^ 2 = ‖DA x‖ ^ 2 + ‖DB (A x)‖ ^ 2
      rw [hDA, hDB, hDA, hDB, hcomm]
      ring
    refine le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_)
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_)
    · simpa only [← pow_two] using hs.le
    · simpa only [← pow_two] using hs.ge
  obtain ⟨U, hU⟩ := exists_unitary_of_equal_norm X Y hxy
  exact ⟨⟨DA, DB, hDA, hDB, U, hU⟩⟩

namespace BidiskDefectData

variable {A B : E →L[ℂ] E}

/-- The algebraic tail space. Its finite-support invariant subspace carries the
squared norm computed by the finite-tail identities below. -/
abbrev TailSpace (E : Type*) := E × (ℕ → BidiskDefectSpace E)

private def liftLeftFun (D : BidiskDefectData A B) (z : TailSpace E) : TailSpace E :=
  (A z.1, fun n => match n with
    | 0 => (D.defectA z.1, (D.unitary (z.2 0)).2)
    | j + 1 => ((D.unitary (z.2 j)).1, (D.unitary (z.2 (j + 1))).2))

private def liftRightFun (D : BidiskDefectData A B) (z : TailSpace E) : TailSpace E :=
  (B z.1, fun n => D.unitary.symm <| match n with
    | 0 => ((z.2 0).1, D.defectB z.1)
    | j + 1 => ((z.2 (j + 1)).1, (z.2 j).2))

/-- First algebraic Andô lift, before completing the tail space. -/
noncomputable def liftLeft (D : BidiskDefectData A B) : TailSpace E →ₗ[ℂ] TailSpace E where
  toFun := liftLeftFun D
  map_add' x y := by
    apply Prod.ext
    · simp [liftLeftFun]
    · funext n
      cases n <;> simp [liftLeftFun, WithLp.add_fst, WithLp.add_snd] <;> rfl
  map_smul' c x := by
    apply Prod.ext
    · simp [liftLeftFun]
    · funext n
      cases n <;> simp [liftLeftFun, WithLp.smul_fst, WithLp.smul_snd] <;> rfl

/-- Second algebraic Andô lift, before completing the tail space. -/
noncomputable def liftRight (D : BidiskDefectData A B) : TailSpace E →ₗ[ℂ] TailSpace E where
  toFun := liftRightFun D
  map_add' x y := by
    apply Prod.ext
    · simp [liftRightFun]
    · funext n
      cases n <;> simp [liftRightFun, WithLp.add_fst, WithLp.add_snd] <;> rw [← map_add D.unitary.symm] <;> rfl
  map_smul' c x := by
    apply Prod.ext
    · simp [liftRightFun]
    · funext n
      cases n <;> simp [liftRightFun, WithLp.smul_fst, WithLp.smul_snd] <;> rw [← map_smul D.unitary.symm] <;> rfl

theorem liftLeft_fst (D : BidiskDefectData A B) (z : TailSpace E) :
    (D.liftLeft z).1 = A z.1 := rfl

theorem liftRight_fst (D : BidiskDefectData A B) (z : TailSpace E) :
    (D.liftRight z).1 = B z.1 := rfl

theorem liftLeft_tail_zero (D : BidiskDefectData A B) (z : TailSpace E) :
    (D.liftLeft z).2 0 = (D.defectA z.1, (D.unitary (z.2 0)).2) := rfl

theorem liftLeft_tail_succ (D : BidiskDefectData A B) (z : TailSpace E) (j : ℕ) :
    (D.liftLeft z).2 (j + 1) = ((D.unitary (z.2 j)).1, (D.unitary (z.2 (j + 1))).2) := rfl

theorem liftRight_tail_zero (D : BidiskDefectData A B) (z : TailSpace E) :
    (D.liftRight z).2 0 = D.unitary.symm ((z.2 0).1, D.defectB z.1) := rfl

theorem liftRight_tail_succ (D : BidiskDefectData A B) (z : TailSpace E) (j : ℕ) :
    (D.liftRight z).2 (j + 1) = D.unitary.symm ((z.2 (j + 1)).1, (z.2 j).2) := rfl

/-- The algebraic lifts commute. The joint defect relation is used exactly
at the zeroth tail coordinate. -/
theorem lift_commute (D : BidiskDefectData A B) (hAB : Commute A B) :
    Commute D.liftLeft D.liftRight := by
  apply LinearMap.ext
  intro z
  change liftLeftFun D (liftRightFun D z) = liftRightFun D (liftLeftFun D z)
  apply Prod.ext
  · exact DFunLike.congr_fun hAB.eq z.1
  · funext n
    cases n with
    | zero =>
      change (D.defectA (B z.1), (D.unitary (D.unitary.symm ((z.2 0).1, D.defectB z.1))).2) =
        D.unitary.symm (D.defectA z.1, D.defectB (A z.1))
      rw [D.unitary.apply_symm_apply]
      rw [← D.unitary_joint_defect z.1, LinearIsometryEquiv.symm_apply_apply]
    | succ n =>
      cases n with
      | zero => simp [liftLeftFun, liftRightFun]
      | succ n => simp [liftLeftFun, liftRightFun]

/-- Any realization whose coefficient maps are the two algebraic lifts commutes. -/
theorem commute_of_intertwines (D : BidiskDefectData A B) (hAB : Commute A B)
    {H : Type*} {embed : H → TailSpace E} (he : Function.Injective embed)
    {L R : H → H} (hL : ∀ z, embed (L z) = D.liftLeft (embed z))
    (hR : ∀ z, embed (R z) = D.liftRight (embed z)) :
    Function.Commute L R := by
  intro z
  apply he
  rw [hL, hR, hR, hL]
  exact DFunLike.congr_fun (D.lift_commute hAB).eq (embed z)

/-- Squared Hilbert norm truncated to the first n tail entries. -/
noncomputable def tailEnergy (n : ℕ) (z : TailSpace E) : ℝ :=
  ‖z.1‖ ^ 2 + ∑ j ∈ Finset.range n, ‖z.2 j‖ ^ 2

omit [InnerProductSpace ℂ E] in
private theorem tailEnergy_succ (n : ℕ) (z : TailSpace E) :
    tailEnergy (n + 1) z = tailEnergy n z + ‖z.2 n‖ ^ 2 := by
  rw [tailEnergy, Finset.sum_range_succ, ← add_assoc, ← tailEnergy]

theorem tailEnergy_liftLeft (D : BidiskDefectData A B) (z : TailSpace E) (n : ℕ) :
    tailEnergy (n + 1) (D.liftLeft z) = tailEnergy n z + ‖(D.unitary (z.2 n)).2‖ ^ 2 := by
  induction n with
  | zero =>
    have htail : (D.liftLeft z).2 0 = (D.defectA z.1, (D.unitary (z.2 0)).2) := rfl
    rw [tailEnergy_succ, htail, WithLp.prod_norm_sq_eq_of_L2]
    change ‖A z.1‖ ^ 2 + 0 + (‖D.defectA z.1‖ ^ 2 + ‖(D.unitary (z.2 0)).2‖ ^ 2) = _
    rw [D.norm_defectA]
    simp [tailEnergy]; ring
  | succ n ih =>
    have htail : (D.liftLeft z).2 (n + 1) =
        ((D.unitary (z.2 n)).1, (D.unitary (z.2 (n + 1))).2) := rfl
    rw [tailEnergy_succ, ih, tailEnergy_succ, htail, WithLp.prod_norm_sq_eq_of_L2]
    change tailEnergy n z + ‖(D.unitary (z.2 n)).2‖ ^ 2 +
      (‖(D.unitary (z.2 n)).1‖ ^ 2 + ‖(D.unitary (z.2 (n + 1))).2‖ ^ 2) = _
    have he := WithLp.prod_norm_sq_eq_of_L2 (D.unitary (z.2 n))
    rw [D.unitary.norm_map] at he
    linarith

theorem tailEnergy_liftRight (D : BidiskDefectData A B) (z : TailSpace E) (n : ℕ) :
    tailEnergy (n + 1) (D.liftRight z) = tailEnergy n z + ‖(z.2 n).1‖ ^ 2 := by
  induction n with
  | zero =>
    rw [tailEnergy_succ]
    change ‖B z.1‖ ^ 2 + 0 + ‖D.unitary.symm ((z.2 0).1, D.defectB z.1)‖ ^ 2 =
      ‖z.1‖ ^ 2 + 0 + ‖(z.2 0).1‖ ^ 2
    rw [D.unitary.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖B z.1‖ ^ 2 + 0 + (‖(z.2 0).1‖ ^ 2 + ‖D.defectB z.1‖ ^ 2) = _
    rw [D.norm_defectB]
    ring
  | succ n ih =>
    rw [tailEnergy_succ, ih, tailEnergy_succ]
    change tailEnergy n z + ‖(z.2 n).1‖ ^ 2 +
      ‖D.unitary.symm ((z.2 (n + 1)).1, (z.2 n).2)‖ ^ 2 =
      tailEnergy n z + ‖z.2 n‖ ^ 2 + ‖(z.2 (n + 1)).1‖ ^ 2
    rw [D.unitary.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change tailEnergy n z + ‖(z.2 n).1‖ ^ 2 +
      (‖(z.2 (n + 1)).1‖ ^ 2 + ‖(z.2 n).2‖ ^ 2) = _
    rw [WithLp.prod_norm_sq_eq_of_L2 (z.2 n)]
    ring

/-- All tail entries at or above n are zero. -/
def TailSupportedBelow (n : ℕ) (z : TailSpace E) : Prop :=
  ∀ j, n ≤ j → z.2 j = 0

theorem liftLeft_supported (D : BidiskDefectData A B) {z : TailSpace E} {n : ℕ}
    (hz : TailSupportedBelow n z) : TailSupportedBelow (n + 1) (D.liftLeft z) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    change ((D.unitary (z.2 j)).1, (D.unitary (z.2 (j + 1))).2) = 0
    rw [hz j (by omega), hz (j + 1) (by omega), map_zero]

theorem liftRight_supported (D : BidiskDefectData A B) {z : TailSpace E} {n : ℕ}
    (hz : TailSupportedBelow n z) : TailSupportedBelow (n + 1) (D.liftRight z) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    change D.unitary.symm ((z.2 (j + 1)).1, (z.2 j).2) = 0
    rw [hz j (by omega), hz (j + 1) (by omega)]
    exact D.unitary.symm.map_zero

theorem lifts_preserve_finite_tailEnergy (D : BidiskDefectData A B) {z : TailSpace E} {n : ℕ}
    (hz : TailSupportedBelow n z) :
    tailEnergy (n + 1) (D.liftLeft z) = tailEnergy n z ∧
      tailEnergy (n + 1) (D.liftRight z) = tailEnergy n z := by
  rw [tailEnergy_liftLeft, tailEnergy_liftRight, hz n le_rfl, map_zero]
  simp

/-- The Hilbert direct sum of the head and a square-summable defect tail. -/
abbrev HilbertTail (E : Type*) [NormedAddCommGroup E] :=
  WithLp 2 (E × lp (fun _ : ℕ => BidiskDefectSpace E) 2)

def hilbertTailRaw (z : HilbertTail E) : TailSpace E :=
  (z.1, z.2)

omit [InnerProductSpace ℂ E] in
theorem hilbertTailRaw_injective : Function.Injective (hilbertTailRaw : HilbertTail E → TailSpace E) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : TailSpace E => z.1) h
  · exact Subtype.ext (congrArg (fun z : TailSpace E => z.2) h)

omit [InnerProductSpace ℂ E] in
private theorem lp_two_norm_sq (u : lp (fun _ : ℕ => BidiskDefectSpace E) 2) :
    ‖u‖ ^ 2 = ∑' j, ‖u j‖ ^ 2 := by
  simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u

omit [InnerProductSpace ℂ E] in
private theorem hilbert_tail_norm_sq (z : HilbertTail E) :
    ‖z‖ ^ 2 = ‖z.1‖ ^ 2 + ∑' j, ‖z.2 j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, lp_two_norm_sq]

omit [InnerProductSpace ℂ E] in
private theorem hilbert_tail_summable (z : HilbertTail E) :
    Summable fun j => ‖z.2 j‖ ^ 2 := by
  simpa [Real.rpow_natCast] using (lp.memℓp z.2).summable (by norm_num)

omit [InnerProductSpace ℂ E] in
private theorem tailEnergy_le_hilbert (z : HilbertTail E) (n : ℕ) :
    tailEnergy n (hilbertTailRaw z) ≤ ‖z‖ ^ 2 := by
  rw [tailEnergy, hilbert_tail_norm_sq]
  exact add_le_add_left ((hilbert_tail_summable z).sum_le_tsum _ (fun _ _ => sq_nonneg _)) _

omit [InnerProductSpace ℂ E] in
private theorem tendsto_tailEnergy (z : HilbertTail E) :
    Tendsto (fun n => tailEnergy n (hilbertTailRaw z)) atTop (𝓝 (‖z‖ ^ 2)) := by
  rw [hilbert_tail_norm_sq]
  exact (tendsto_const_nhds (x := ‖z.1‖ ^ 2)).add
    (hilbert_tail_summable z).hasSum.tendsto_sum_nat

omit [InnerProductSpace ℂ E] in
private theorem tail_memℓp_of_energy_bound (z : TailSpace E) {C : ℝ}
    (h : ∀ n, tailEnergy (n + 1) z ≤ C) : Memℓp z.2 2 := by
  apply memℓp_gen'
  intro s
  let n := s.sup id
  have hsub : s ⊆ Finset.range (n + 1) := by
    intro j hj
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have he : (∑ j ∈ s, ‖z.2 j‖ ^ 2) ≤ tailEnergy (n + 1) z := calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖z.2 j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := le_add_of_nonneg_left (sq_nonneg ‖z.1‖)
  simpa [Real.rpow_natCast] using he.trans (h n)

private noncomputable def completeLift (L : TailSpace E →ₗ[ℂ] TailSpace E)
    (hUpper : ∀ z : HilbertTail E, ∀ n, tailEnergy (n + 1) (L (hilbertTailRaw z)) ≤ ‖z‖ ^ 2)
    (hLower : ∀ z : HilbertTail E, ∀ n, tailEnergy n (hilbertTailRaw z) ≤
      tailEnergy (n + 1) (L (hilbertTailRaw z))) : HilbertTail E →ₗᵢ[ℂ] HilbertTail E where
  toLinearMap :=
    { toFun := fun z => ((L (hilbertTailRaw z)).1, ⟨(L (hilbertTailRaw z)).2,
        tail_memℓp_of_energy_bound _ (hUpper z)⟩)
      map_add' := by
        intro x y
        apply hilbertTailRaw_injective
        change L (hilbertTailRaw x + hilbertTailRaw y) = L (hilbertTailRaw x) + L (hilbertTailRaw y)
        exact map_add L _ _
      map_smul' := by
        intro c x
        apply hilbertTailRaw_injective
        change L (c • hilbertTailRaw x) = c • L (hilbertTailRaw x)
        exact map_smul L _ _ }
  norm_map' := by
    intro z
    let w : HilbertTail E :=
      ((L (hilbertTailRaw z)).1, ⟨(L (hilbertTailRaw z)).2, tail_memℓp_of_energy_bound _ (hUpper z)⟩)
    change ‖w‖ = ‖z‖
    have hu : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      le_of_tendsto ((tendsto_tailEnergy w).comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall (hUpper z))
    have hl : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      le_of_tendsto (tendsto_tailEnergy z) (Eventually.of_forall fun n =>
        (hLower z n).trans (tailEnergy_le_hilbert w (n + 1)))
    refine le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_)
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_)
    · simpa only [← pow_two] using hu
    · simpa only [← pow_two] using hl

omit [InnerProductSpace ℂ E] in
private theorem left_component_le (z : BidiskDefectSpace E) : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [InnerProductSpace ℂ E] in
private theorem right_component_le (z : BidiskDefectSpace E) : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- First Andô lift on the square-summable Hilbert tail. -/
noncomputable def hardyLeft (D : BidiskDefectData A B) : HilbertTail E →ₗᵢ[ℂ] HilbertTail E :=
  completeLift D.liftLeft
    (fun z n => by
      rw [tailEnergy_liftLeft]
      refine le_trans ?_ (tailEnergy_le_hilbert z (n + 1))
      rw [tailEnergy_succ]
      exact add_le_add_left ((right_component_le _).trans_eq (congrArg (· ^ 2)
        (D.unitary.norm_map ((hilbertTailRaw z).2 n)))) _)
    (fun z n => by rw [tailEnergy_liftLeft]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Second Andô lift on the square-summable Hilbert tail. -/
noncomputable def hardyRight (D : BidiskDefectData A B) : HilbertTail E →ₗᵢ[ℂ] HilbertTail E :=
  completeLift D.liftRight
    (fun z n => by
      rw [tailEnergy_liftRight]
      refine le_trans ?_ (tailEnergy_le_hilbert z (n + 1))
      rw [tailEnergy_succ]
      exact add_le_add_left (left_component_le _) _)
    (fun z n => by rw [tailEnergy_liftRight]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem hardyLeft_fst (D : BidiskDefectData A B) (z : HilbertTail E) :
    (D.hardyLeft z).1 = A z.1 := rfl

theorem hardyRight_fst (D : BidiskDefectData A B) (z : HilbertTail E) :
    (D.hardyRight z).1 = B z.1 := rfl

theorem hardy_lifts_commute (D : BidiskDefectData A B) (hAB : Commute A B) :
    Commute D.hardyLeft.toContinuousLinearMap D.hardyRight.toContinuousLinearMap := by
  have hc : Function.Commute (fun z => D.hardyLeft z) (fun z => D.hardyRight z) :=
    D.commute_of_intertwines hAB hilbertTailRaw_injective (fun _ => rfl) (fun _ => rfl)
  apply ContinuousLinearMap.ext
  exact hc

end BidiskDefectData

end Tridisk
