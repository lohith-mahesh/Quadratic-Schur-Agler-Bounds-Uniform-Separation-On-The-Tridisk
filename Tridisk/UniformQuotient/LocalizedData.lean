import Tridisk.UniformQuotient.LocalRecovery

/-! # Assembling localization data across the sequence -/

open Filter Set

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

/-- All data at one sequence coordinate: a near-norming evaluation, its rescaled
version, an atom dominated by its polynomial peak, and the required window estimate. -/
structure LocalizedDatum (d : ℕ) (i : Fin d) (n : ℕ) where
  scale : ℝ
  recovery : LocalRecovery d
  atom : BoundedHolomorphic d
  scale_ge : (n : ℝ) ≤ scale
  finite_atom : atom ∈ finiteSchurAgler d
  pointwise_bound : ∀ z : OpenPolydisk d, ‖atom.val z‖ ≤ ‖encodingPeak n (z.val i)‖
  norming : ‖recovery.map recovery.polynomial - 1‖ ≤ peakBudget n
  window : ∀ w : OpenPolydisk d,
    let z := recovery.pullbackMap.mapOpen (recovery.rescaleMap.mapOpen w)
    z.val i ∈ (separatedPeak n).neighborhood ∧
    atom.val z = encodingPeak n (z.val i) * recovery.polynomial.val (recovery.rescaleMap.mapOpen w) ∧
    ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n
  vanish : ∀ f C, UniformlyBoundedEvaluation f C →
    ‖recovery.map (recovery.pullbackMap.pullback f)‖ ≤ C / scale

/-- A verified datum at each coordinate implies the full uniform-quotient conclusion. -/
theorem separation_of_localized_data {d : ℕ} {i : Fin d} (D : ∀ n, LocalizedDatum d i n) :
    HasNormOneQuotientCopy (finiteSchurAgler d) := by
  let g : PeakCoding d i :=
    ⟨fun n ↦ (D n).atom.representative, fun n z hz ↦ by
      let w : OpenPolydisk d := ⟨z, hz⟩
      change ‖(D n).atom.representative w‖ ≤ ‖encodingPeak n (z i)‖
      rw [(D n).atom.representative_eq w]
      exact (D n).pointwise_bound w⟩
  have hf (n : ℕ) : g.encode (singleSequence n) ∈ finiteSchurAgler d := by
    have h : g.encode (singleSequence n) = (D n).atom := by
      apply Subtype.ext
      exact BoundedContinuousFunction.ext (fun z ↦ by
        rw [g.encode_single_apply]
        exact (D n).atom.representative_eq z)
    rw [h]
    exact (D n).finite_atom
  have hM : Tendsto (fun n ↦ (D n).scale) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (D n).scale_ge) (tendsto_natCast_atTop_atTop (R := ℝ))
  refine separation_of_local_recoveries g (fun n ↦ (D n).recovery) (fun n ↦ (D n).scale) hM
    hf (fun n ↦ (D n).norming) ?_ (fun n ↦ (D n).vanish)
  intro n w
  obtain ⟨h₁, h₂, h₃⟩ := (D n).window w
  refine ⟨h₁, ?_, h₃⟩
  change (D n).atom.representative _ = _
  exact ((D n).atom.representative_eq _).trans h₂

end Tridisk.UniformQuotient

