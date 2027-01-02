import Tridisk.Certificates.PinnedSliceReplayAssembly
import Tridisk.Certificates.PinnedSliceReplayChecked
import Tridisk.Certificates.PinnedSliceReplayBJoinData
import Tridisk.Certificates.PinnedSliceReplayMJoinData
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData
import Tridisk.Certificates.PinnedSlicePolygonData

/-! The exact numerical certificate for the unrestricted pinned-slice
bound (61899/50000). -/

namespace Tridisk.MixedDegree

open Tridisk.Certificates
open scoped ENNReal

/-- The complete checked rectangle, radial and polygon data. -/
noncomputable def pinnedSliceUniversalCertificate : PinnedSliceCompleteCertificate :=
  pinnedSliceReplayCertificate pinnedPolygonAt pinnedPolygonHeaderAt_eq
    (fun i => pinnedSliceReplayMJoins_checked i) (fun i => pinnedSliceReplayBJoins_checked i)
    (fun i => pinnedSliceReplayPolygonJoins_checked i) pinnedSliceReplayRoot_checked

/-- Manuscript Theorem 4.1, including the common scalar envelope at the exact
polydisk norm budget, for each choice of distinguished coordinate. -/
theorem quadratic_torus_slice_envelope_pinnedSliceUpperBound (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (i : Fin 3) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A+C ≤ (61899/50000)*(polydiskNorm p).toReal ∧
      ∀ (z : Torus 3) (w : ℂ),
        ‖MvPolynomial.eval (Function.update z.val i w) p‖ ≤ A+C*‖w‖^2 :=
  quadratic_torus_slice_envelope_of_chart
    (pinnedSliceChartBound_of_certificate pinnedSliceUniversalCertificate) p hp i

/-- Every tridisk quadratic satisfies the improved exact pinned-slice
estimate (61899/50000=1.23798). -/
theorem quadratic_schurAgler_le_pinnedSliceUpperBound (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) :
    schurAglerNorm p ≤ ENNReal.ofReal (61899/50000) * polydiskNorm p := by
  have htop : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  have h := quadratic_schurAgler_le_of_pinned_certificate pinnedSliceUniversalCertificate p hp
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 61899/50000),ENNReal.ofReal_toReal htop] at h

/-- The unrestricted quadratic tridisk constant is at most (1.23798). -/
theorem quadraticConstant_le_pinnedSliceUpperBound :
    quadraticConstant ≤ ENNReal.ofReal (61899/50000) :=
  quadraticConstant_le_of_pinned_certificate pinnedSliceUniversalCertificate

/-- The equilateral lower bound and improved unrestricted upper bound. -/
theorem unrestricted_quadratic_bounds_pinnedSlice :
    ENNReal.ofReal gamma ≤ quadraticConstant ∧
      quadraticConstant ≤ ENNReal.ofReal (61899/50000) :=
  ⟨gamma_le_quadraticConstant,quadraticConstant_le_pinnedSliceUpperBound⟩

end Tridisk.MixedDegree
