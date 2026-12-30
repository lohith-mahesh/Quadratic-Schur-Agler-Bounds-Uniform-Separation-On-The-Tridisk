import Tridisk.FiniteMoments.GridCyclicPowers
import Tridisk.FiniteMoments.GridHilbert
import Tridisk.FiniteMoments.GridSpectrum

/-! # Wrapped contraction tuples and polynomial orbits -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators ENNReal ComplexOrder

variable {m : ℕ} [NeZero m]

/-- The admissible grid tests are precisely the finite-dimensional commuting
contraction tuples satisfying the coordinate power identities. -/
def IsGridTuple {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℕ) (r : ℝ) (T : ContractionTuple 3 E) : Prop :=
  ∀ i, (T.operator i) ^ m = ((r : ℂ)^m) • 1

private theorem toLinearMap_power_apply {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Operator E) (n : ℕ) (x : E) :
    (T.toLinearMap ^ n) x = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ContinuousLinearMap.mul_apply, ih]
    rfl

theorem isGridTuple_iff_onSpectrum {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) (T : ContractionTuple 3 E) :
    IsGridTuple m r T ↔ OnSpectrum m r (fun i => (T.operator i).toLinearMap) := by
  have hcomm (i j : Fin 3) :
      Commute (T.operator i).toLinearMap (T.operator j).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (T.commutes i j).eq x
  rw [onSpectrum_iff_powers hm hr _ hcomm]
  constructor
  · intro h i
    apply LinearMap.ext
    intro x
    rw [toLinearMap_power_apply, h i]
    rfl
  · intro h i
    apply ContinuousLinearMap.ext
    intro x
    rw [← toLinearMap_power_apply, h i]
    rfl

/-- Extended supremum over finite-dimensional tests with the prescribed
joint spectrum. -/
noncomputable def spectralGridNorm (m : ℕ) (r : ℝ) (p : Polynomial 3) : ℝ≥0∞ :=
  sSup {x | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : FiniteDimensional ℂ E) (T : ContractionTuple 3 E) (_ : IsGridTuple m r T),
        x = ENNReal.ofReal ‖evaluate p T‖}

theorem spectralGridNorm_le (m : ℕ) (r : ℝ) (p : Polynomial 3) :
    spectralGridNorm m r p ≤ schurAglerNorm p := by
  apply sSup_le
  rintro x ⟨E, g, h, hf, T, hT, rfl⟩
  letI := g
  letI := h
  letI := hf
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact evaluation_le_schurAglerNorm p T

theorem evaluation_le_spectralGridNorm {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (p : Polynomial 3)
    (m : ℕ) (r : ℝ) (T : ContractionTuple 3 E) (hT : IsGridTuple m r T) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ spectralGridNorm m r p :=
  le_sSup ⟨E, inferInstance, inferInstance, inferInstance, T, hT, rfl⟩

/-- A feasible metric realizes a wrapped coordinate tuple. -/
noncomputable def wrappedTuple {G : Matrix (Box m) (Box m) ℂ} (hG : G.PosSemidef)
    (w : ℂ) (h : ∀ i x, energy G (wrap w i x) ≤ energy G x) :
    ContractionTuple 3 (MetricHilbert hG) where
  operator i := metricOperator hG (wrap w i) (h i)
  contractive i := metricOperator_norm_le hG _ _
  commutes i j := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := metricMk_surjective hG v
    simp only [ContinuousLinearMap.mul_apply, metricOperator_mk]
    exact congrArg (metricMk hG) (LinearMap.congr_fun (wrap_commute w i j).eq x)

private theorem wrappedTuple_pow_mk {G : Matrix (Box m) (Box m) ℂ} (hG : G.PosSemidef)
    (w : ℂ) (h : ∀ i x, energy G (wrap w i x) ≤ energy G x)
    (i : Fin 3) (n : ℕ) (x : Box m → ℂ) :
    ((wrappedTuple hG w h).operator i ^ n) (metricMk hG x) =
      metricMk hG ((wrap w i ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' ((wrappedTuple hG w h).operator i), pow_succ' (wrap w i),
      ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]
    exact metricOperator_mk hG _ _ _

theorem wrappedTuple_isGrid {G : Matrix (Box m) (Box m) ℂ} (hG : G.PosSemidef)
    (r : ℝ) (hr : 0 < r) (h : ∀ i x, energy G (wrap ((r : ℂ)^m) i x) ≤ energy G x) :
    IsGridTuple m r (wrappedTuple hG ((r : ℂ)^m) h) := by
  intro i
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := metricMk_surjective hG v
  rw [wrappedTuple_pow_mk, wrap_pow (by exact_mod_cast hr.ne')]
  simp

end Tridisk.FiniteMoments.Grid
