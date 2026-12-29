import Tridisk.Foundations.QuadraticRealification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Exact real positive-semidefinite supremum for homogeneous quadratic
evaluation. This does not yet assert dual attainment or an extremal rank. -/

namespace Tridisk

open scoped ENNReal
open ComplexConjugate

/-- The real paired-diagonal Gram constraint of the quadratic program. -/
def IsQuadraticGram {d : ℕ} (K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ) : Prop :=
  K.PosSemidef ∧ ∀ i, K (.inl i) (.inl i) + K (.inr i) (.inr i) ≤ 1

noncomputable def realGramNorm {d : ℕ} (A : Fin d → Fin d → ℂ) : ℝ≥0∞ :=
  sSup {r | ∃ K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ,
    IsQuadraticGram K ∧ r = ENNReal.ofReal (realGramScore A K)}

theorem realGramScore_le_realGramNorm {d : ℕ} (A : Fin d → Fin d → ℂ)
    (K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ) (hK : IsQuadraticGram K) :
    ENNReal.ofReal (realGramScore A K) ≤ realGramNorm A :=
  le_sSup ⟨K, hK, rfl⟩

private theorem quadraticPairing_rotate {d : ℕ} {ι : Type} [Fintype ι]
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) (r : ℂ) :
    quadraticPairing A (fun i k => r * u i k) = r ^ 2 * quadraticPairing A u := by
  have h (i j : Fin d) :
      (∑ k, (r * u i k) * (r * u j k)) = r ^ 2 * (∑ k, u i k * u j k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [quadraticPairing, h]
  simp_rw [mul_left_comm (A _ _), ← Finset.mul_sum]

private theorem exists_square_phase (z : ℂ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (r ^ 2 * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (conj z / ((‖z‖ : ℝ) : ℂ)) (by decide : 0 < (2 : ℕ))
  have hn := congrArg norm hr
  simp only [norm_pow, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm] at hn
  rw [div_self hp.ne'] at hn
  have hn' : ‖r‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)
  refine ⟨r, hn', ?_⟩
  have h : r ^ 2 * z = ((‖z‖ : ℝ) : ℂ) := by
    rw [hr, div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj, ← Complex.sq_norm]
    rw [Complex.ofReal_pow, pow_two]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  rw [h, Complex.ofReal_re]

theorem quadraticPairingNorm_eq_realGramNorm {d : ℕ} (A : Fin d → Fin d → ℂ) :
    quadraticPairingNorm A = realGramNorm A := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨ι, hι, u, hu, rfl⟩
    obtain ⟨r, hr, hreal⟩ := exists_square_phase (quadraticPairing A u)
    let v (i : Fin d) (k : ι) := r * u i k
    have hv (i : Fin d) : ∑ k, ‖v i k‖ ^ 2 ≤ 1 := by
      simpa [v, norm_mul, hr] using hu i
    have hK : IsQuadraticGram (realGram v) :=
      ⟨realGram_posSemidef v, fun i => (realGram_diagonal v i).trans_le (hv i)⟩
    have h := realGramScore_le_realGramNorm A _ hK
    rwa [realGramScore_eq_re_pairing, quadraticPairing_rotate, hreal] at h
  · refine sSup_le ?_
    rintro _ ⟨K, hk, rfl⟩
    obtain ⟨u, rfl⟩ := exists_realGram_of_posSemidef hk.1
    have hu (i : Fin d) : ∑ k, ‖u i k‖ ^ 2 ≤ 1 :=
      (realGram_diagonal u i).symm.trans_le (hk.2 i)
    rw [realGramScore_eq_re_pairing]
    exact (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans
      (quadraticPairing_le_pairingNorm A u hu)

theorem schurAglerNorm_realGramProgram {d : ℕ} (A : Fin d → Fin d → ℂ) :
    schurAglerNorm (quadraticPolynomial A) = realGramNorm A :=
  (schurAglerNorm_quadraticPolynomial A).trans (quadraticPairingNorm_eq_realGramNorm A)

end Tridisk
