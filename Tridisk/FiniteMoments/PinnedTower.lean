import Tridisk.FiniteMoments.PartialGradeLifts
import Tridisk.FiniteMoments.PinnedGrade

/-! # A feasible pinned Gram produces a commuting Hilbert tower -/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace

variable {d N : ℕ} {G : Gram d N}

private noncomputable def shiftBetween (hG : IsPinnedGram G) {j k : ℕ}
    (hj : j < N) (e : k = j + 1) (v : Fin d) :
    pinnedGrade hG j →L[ℂ] pinnedGrade hG k := by
  subst k
  exact pinnedShift hG j hj v

private theorem shiftBetween_basis (hG : IsPinnedGram G) {j k : ℕ}
    (hj : j < N) (e : k = j + 1) (v : Fin d) (a : DegreeBall d N)
    (ha : degree a.val ≤ j) :
    (shiftBetween hG hj e v ⟨pinnedBasis hG a, pinnedBasis_mem_grade hG a ha⟩).val =
      pinnedBasis hG ⟨a.val + coordinate v, by simp; omega⟩ := by
  subst k
  exact pinnedShift_basis hG hj v a ha

private theorem shiftBetween_commute (hG : IsPinnedGram G) {j k l : ℕ}
    (hj : j < N) (hk : k < N) (e : k = j + 1) (e' : l = k + 1)
    (v w : Fin d) (x : pinnedGrade hG j) :
    shiftBetween hG hk e' v (shiftBetween hG hj e w x) =
      shiftBetween hG hk e' w (shiftBetween hG hj e v x) := by
  subst k
  subst l
  exact pinnedShift_commute hG hj hk v w x

noncomputable def pinnedTower (hG : IsPinnedGram G) :
    PartialGradeShifts d (fun i : Fin N => pinnedGrade hG (N - i.val)) where
  step v i h := shiftBetween hG (by change N - (i.val + 1) < N; omega)
    (by change N - i.val = N - (i.val + 1) + 1; omega) v
  contractive v i h := by
    have H (j k : ℕ) (hj : j < N) (e : k = j + 1) : ‖shiftBetween hG hj e v‖ ≤ 1 := by
      subst k
      exact pinnedShift_norm_le hG hj v
    apply H
  commute v w i h x := by exact shiftBetween_commute hG _ _ _ _ v w x

noncomputable def towerUnit (hG : IsPinnedGram G) : (pinnedTower hG).Space :=
  fun i => ⟨pinnedUnit hG, pinnedUnit_mem_grade hG (N - i.val)⟩

noncomputable def towerOutput (hG : IsPinnedGram G) (y : GramHilbert hG.posSemidef)
    (hy : y ∈ pinnedGrade hG 2) : (pinnedTower hG).Space :=
  fun i => if h : i.val + 1 < N then ⟨y, pinnedGrade_mono hG (by omega) hy⟩ else 0

@[simp] theorem towerUnit_norm (hG : IsPinnedGram G) (i : Fin N) :
    ‖towerUnit hG i‖ = 1 := pinnedUnit_norm hG

theorem towerOutput_norm_le (hG : IsPinnedGram G) (y : GramHilbert hG.posSemidef)
    (hy : y ∈ pinnedGrade hG 2) (hyn : ‖y‖ ≤ 1) (i : Fin N) :
    ‖towerOutput hG y hy i‖ ≤ 1 := by
  by_cases h : i.val + 1 < N
  · simpa [towerOutput, h] using hyn
  · simp [towerOutput, h]

theorem towerWord_apply (hG : IsPinnedGram G) (w : List (Fin d))
    (i : Fin N) (h : i.val + w.length < N) :
    ((w.map (pinnedTower hG).lift).prod (towerUnit hG) i).val =
      pinnedBasis hG ⟨wordExponent w, by simp; omega⟩ := by
  induction w generalizing i with
  | nil => rfl
  | cons v w ih =>
    have h₁ : i.val + 1 < N := by simp at h; omega
    have h₂ : (⟨i.val + 1, h₁⟩ : Fin N).val + w.length < N := by
      change i.val + 1 + w.length < N
      simp at h
      omega
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply,
      PartialGradeShifts.lift_apply, dif_pos h₁]
    -- Only the value in the common Hilbert realization matters.
    have hdeg : degree (wordExponent w) ≤ N - (i.val + 1) := by
      change i.val + 1 + w.length < N at h₂
      simp; omega
    have hw : ((w.map (pinnedTower hG).lift).prod (towerUnit hG) ⟨i.val + 1, h₁⟩) =
        ⟨pinnedBasis hG ⟨wordExponent w, by simp; omega⟩,
          pinnedBasis_mem_grade hG _ hdeg⟩ := Subtype.ext (ih _ h₂)
    rw [hw]
    change (shiftBetween hG (j := N - (i.val + 1)) (k := N - i.val)
      (by omega) (by omega) v _).val = _
    rw [shiftBetween_basis hG _ _ v _ hdeg]
    congr 1
    apply Subtype.ext
    simp [wordExponent, add_comm]

theorem towerWordCorner (hG : IsPinnedGram G) (w : List (Fin d))
    (i : Fin N) (hi : i.val + 1 < N) (hw : i.val + w.length < N)
    (y : GramHilbert hG.posSemidef) (hy : y ∈ pinnedGrade hG 2) :
    ⟪towerOutput hG y hy i, (w.map (pinnedTower hG).lift).prod (towerUnit hG) i⟫_ℂ =
      ⟪y, pinnedBasis hG ⟨wordExponent w, by simp; omega⟩⟫_ℂ := by
  rw [towerOutput, dif_pos hi]
  change ⟪y, ((w.map (pinnedTower hG).lift).prod (towerUnit hG) i).val⟫_ℂ = _
  rw [towerWord_apply hG w i hw]

end Tridisk.FiniteMoments
