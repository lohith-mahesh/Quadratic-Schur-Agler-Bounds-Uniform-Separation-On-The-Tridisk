import Tridisk.ContactGeometry.ContactPhase
import Tridisk.ContactGeometry.PinnedOneCoordinate

/-! A one-coordinate disk-contractive interpolant excludes a supporting
corner of modulus greater than one on a two-point support. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped InnerProductSpace ENNReal ComplexOrder

/-- A disk-contractive quadratic in a single original coordinate matches
both contact values of a scalar-normalized tridisk quadratic. -/
theorem exists_twoContact_interpolant (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hn : polydiskNorm p ≤ 1) (x z : Torus 3)
    (hx : ‖eval x.val p‖ = 1) (hz : ‖eval z.val p‖ = 1) :
    ∃ i : Fin 3, ∃ a b c : ℂ,
      let q := coordinateDiskQuadratic i a b c
      q.totalDegree ≤ 2 ∧ polydiskNorm q ≤ 1 ∧
        eval x.val q = eval x.val p ∧ eval z.val q = eval z.val p := by
  obtain ⟨i,a,b,c,h,ha,hb⟩ := exists_oneCoordinate_diskQuadratic_at_contacts p hp hn x z hx hz
  exact ⟨i,a,b,c, coordinateDiskQuadratic_degree_le i a b c,
    coordinateDiskQuadratic_scalar_le_one i a b c h, by simpa using ha, by simpa using hb⟩

/-- For a pinned Gram, if a corner is a linear combination of the two
contact evaluations on the degree-two space, it has modulus at most one. -/
theorem pinned_twoContact_corner_le_one {N : ℕ} {G : Gram 3 N}
    (hN : 2 ≤ N) (hG : IsPinnedGram G) (y : GramHilbert hG.posSemidef) (hy : ‖y‖ = 1)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) (hn : polydiskNorm p ≤ 1) (x z : Torus 3)
    (hx : ‖eval x.val p‖ = 1) (hz : ‖eval z.val p‖ = 1)
    (α β : ℂ) (hs : ∀ q : Polynomial 3, q.totalDegree ≤ 2 →
      ⟪y, pinnedMomentVector hG q⟫_ℂ = α * eval x.val q + β * eval z.val q) :
    ‖⟪y, pinnedMomentVector hG p⟫_ℂ‖ ≤ 1 := by
  obtain ⟨i,a,b,c,h,ha,hb⟩ := exists_oneCoordinate_diskQuadratic_at_contacts p hp hn x z hx hz
  let q := coordinateDiskQuadratic i a b c
  have hq := coordinateDiskQuadratic_degree_le i a b c
  have he : ⟪y, pinnedMomentVector hG p⟫_ℂ = ⟪y, pinnedMomentVector hG q⟫_ℂ := by
    rw [hs p hp, hs q hq]
    simp [q, ha, hb]
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hy, one_mul]
  exact pinnedMoment_coordinateDiskQuadratic_le_one hG hN i a b c h

/-- The same exclusion for an actual corner of a commuting contraction tuple. -/
theorem operator_twoContact_corner_le_one {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ContractionTuple 3 E) (u y : E) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) (hn : polydiskNorm p ≤ 1) (x z : Torus 3)
    (hx : ‖eval x.val p‖ = 1) (hz : ‖eval z.val p‖ = 1)
    (α β : ℂ) (hs : ∀ q : Polynomial 3, q.totalDegree ≤ 2 →
      ⟪y, evaluate q T u⟫_ℂ = α * eval x.val q + β * eval z.val q) :
    ‖⟪y, evaluate p T u⟫_ℂ‖ ≤ 1 := by
  obtain ⟨i,a,b,c,h,ha,hb⟩ := exists_oneCoordinate_diskQuadratic_at_contacts p hp hn x z hx hz
  let q := coordinateDiskQuadratic i a b c
  have hq := coordinateDiskQuadratic_degree_le i a b c
  have he : ⟪y, evaluate p T u⟫_ℂ = ⟪y, evaluate q T u⟫_ℂ := by
    rw [hs p hp, hs q hq]
    simp [q, ha, hb]
  let S : ContractionTuple 1 E :=
    ⟨fun _ => T.operator i, fun _ => T.contractive i, fun _ _ => Commute.refl _⟩
  let r := coordinateDiskQuadratic (0 : Fin 1) a b c
  have hEq : evaluate q T = evaluate r S := by
    simp [← evaluationHom_eq_evaluate, q, r, coordinateDiskQuadratic, S, ← MvPolynomial.algebraMap_eq]
  have hR : ‖evaluate r S‖ ≤ 1 :=
    (evaluate_le_polydiskNorm_disk r S).trans (by
      have hh := coordinateDiskQuadratic_scalar_le_one (0 : Fin 1) a b c h
      simpa [r] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) hh)
  rw [he,hEq]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hy,one_mul]
  exact ((evaluate r S).le_opNorm u).trans (by simpa [hu] using hR)

end Tridisk.ContactGeometry
