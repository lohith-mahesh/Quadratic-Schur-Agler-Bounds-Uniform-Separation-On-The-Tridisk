import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The simultaneous spectral condition for a finite grid -/

namespace Tridisk.FiniteMoments.Grid

open Module.End Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem rootOfScaledUnity_iff {m : ℕ} {r : ℝ} (hr : r ≠ 0) (μ : ℂ) :
    μ^m = (r : ℂ)^m ↔ ∃ ζ : ℂ, ζ^m = 1 ∧ μ = (r : ℂ)*ζ := by
  constructor
  · intro h
    have hR := Complex.ofReal_ne_zero.mpr hr
    refine ⟨μ / r, ?_, ?_⟩
    · rw [div_pow, h, div_self (pow_ne_zero _ hR)]
    · rw [mul_comm, div_mul_cancel₀ _ hR]
  · rintro ⟨ζ, h, rfl⟩
    rw [mul_pow, h, mul_one]

/-- The joint spectral spaces for the prescribed grid span the space. This
characterization of simultaneous diagonalizability does not impose
orthogonality. -/
def OnSpectrum (m : ℕ) (r : ℝ) (T : Fin 3 → Module.End ℂ E) : Prop :=
  (⨆ χ : Fin 3 → {μ : ℂ // μ ^ m = (r : ℂ) ^ m},
      ⨅ i, (T i).eigenspace (χ i).1) = ⊤

theorem mem_eigenspace_pow {S : Module.End ℂ E} {v : E} {μ : ℂ}
    (hv : v ∈ S.eigenspace μ) (n : ℕ) : (S ^ n) v = μ^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, mem_eigenspace_iff.mp hv,
        smul_smul, pow_succ]

set_option maxHeartbeats 1000000 in
theorem onSpectrum_iff_powers [FiniteDimensional ℂ E] {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (T : Fin 3 → Module.End ℂ E) (hT : ∀ i j, Commute (T i) (T j)) :
    OnSpectrum m r T ↔ ∀ i, T i ^ m = ((r : ℂ) ^ m) • 1 := by
  constructor
  · intro h i
    apply sub_eq_zero.mp
    apply LinearMap.ker_eq_top.mp
    unfold OnSpectrum at h
    apply top_unique
    rw [← h]
    refine iSup_le fun χ v hv => ?_
    rw [Submodule.mem_iInf] at hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mem_eigenspace_pow (hv i),
      (χ i).property]
    simp
  · intro hp
    have hss (i : Fin 3) : (T i).IsSemisimple := by
      refine isSemisimple_of_squarefree_aeval_eq_zero
          (p := X^m - C ((r : ℂ)^m)) ?_ ?_
      · exact (separable_X_pow_sub_C _ (by exact_mod_cast hm.ne') (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))).squarefree
      · simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
          hp i, smul_pow, one_pow, sub_self]
    have hsp := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      T (fun i j _ => hT i j) (fun i => iSup_maxGenEigenspace_eq_top (T i))
    simp_rw [fun i (μ : ℂ) => (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ] at hsp
    unfold OnSpectrum
    apply top_unique
    rw [← hsp]
    refine iSup_le fun χ => ?_
    by_cases hn : ∀ i, χ i ^ m = (r : ℂ) ^ m
    · let χ' : Fin 3 → {μ : ℂ // μ ^ m = (r : ℂ)^m} := fun i => ⟨χ i, hn i⟩
      exact le_iSup (fun χ' : Fin 3 → {μ : ℂ // μ ^ m = (r : ℂ)^m} =>
        ⨅ i, (T i).eigenspace (χ' i).1) χ'
    · push_neg at hn
      obtain ⟨i, hi⟩ := hn
      intro v hv
      rw [Submodule.mem_iInf] at hv
      have hv' := mem_eigenspace_pow (hv i) m
      rw [hp i] at hv'
      have hz : (χ i ^ m - (r : ℂ) ^ m) • v = 0 := by
        simp [sub_smul, ← hv']
      have : v = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)
      simp [this]

end Tridisk.FiniteMoments.Grid
