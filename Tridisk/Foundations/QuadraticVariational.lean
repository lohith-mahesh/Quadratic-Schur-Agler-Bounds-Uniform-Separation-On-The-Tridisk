import Tridisk.Foundations.QuadraticRealization
import Tridisk.Foundations.QuadraticPolarization
import Tridisk.Foundations.CornerCoordinates
import Tridisk.Foundations.UnitCorners
import Tridisk.Foundations.CoefficientBound

/-! The operator supremum for quadratics is exactly the supremum of finite
bilinear column pairings. This is the variational step before the real
semidefinite formulation, dual attainment, and rank reduction. -/

namespace Tridisk

open scoped ENNReal InnerProductSpace

/-- Supremum over all finite columns with Euclidean norm at most one. -/
noncomputable def quadraticPairingNorm {d : ℕ} (A : Fin d → Fin d → ℂ) : ℝ≥0∞ :=
  sSup {r | ∃ (ι : Type) (_ : Fintype ι) (u : Fin d → ι → ℂ),
    (∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) ∧ r = ENNReal.ofReal ‖quadraticPairing A u‖}

theorem quadraticPairing_le_pairingNorm {d : ℕ} {ι : Type} [Fintype ι]
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    ENNReal.ofReal ‖quadraticPairing A u‖ ≤ quadraticPairingNorm A :=
  le_sSup ⟨ι, inferInstance, u, hu, rfl⟩

theorem schurAglerNorm_quadraticPolynomial {d : ℕ} (A : Fin d → Fin d → ℂ) :
    schurAglerNorm (quadraticPolynomial A) = quadraticPairingNorm A := by
  let B := quadraticPairingNorm A
  have hlow : B ≤ schurAglerNorm (quadraticPolynomial A) := by
    refine sSup_le ?_
    rintro _ ⟨ι, hι, u, hu, rfl⟩
    exact quadraticPairing_le_schurAglerNorm A u hu
  have htop : B ≠ ⊤ := (hlow.trans_lt (schurAglerNorm_lt_top _)).ne
  apply le_antisymm _ hlow
  refine sSup_le ?_
  rintro _ ⟨E, g, hE, hEc, T, rfl⟩
  letI := g
  letI := hE
  letI := hEc
  change ENNReal.ofReal ‖evaluate (quadraticPolynomial A) T‖ ≤ B
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  apply norm_le_of_unit_corners _ ENNReal.toReal_nonneg
  intro x y hx hy
  obtain ⟨n, _, X, Y, hX, hY, hXY⟩ :=
    exists_operatorCorner_coordinates T x y hx.le hy.le
  let u (i : Fin d) := polarizedColumn (X i) (Y i)
  have hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1 :=
    fun i => polarizedColumn_subunit _ _ (hX i) (hY i)
  have hpair (i j : Fin d) :
      (∑ k, u i k * u j k) = ⟪y, (T.operator i * T.operator j) x⟫_ℂ := by
    rw [show (∑ k, u i k * u j k) = _ from polarizedColumn_bilinear (X i) (Y i) (X j) (Y j),
      hXY i j]
    have hsecond : (∑ k, Y i k * X j k) = ⟪y, (T.operator i * T.operator j) x⟫_ℂ := by
      simp_rw [mul_comm (Y i _)]
      rw [hXY j i, (T.commutes j i).eq]
    rw [hsecond]
    ring
  have heval : ⟪y, evaluate (quadraticPolynomial A) T x⟫_ℂ = quadraticPairing A u := by
    rw [evaluate_quadraticPolynomial]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum,
      inner_smul_right, quadraticPairing, hpair]
  rw [heval]
  have hbound := ENNReal.toReal_mono htop (quadraticPairing_le_pairingNorm A u hu)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hbound

end Tridisk
