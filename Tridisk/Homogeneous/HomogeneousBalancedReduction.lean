import Tridisk.Homogeneous.OptimalTakagi
import Tridisk.Homogeneous.TriangleForcesBalance
import Tridisk.Homogeneous.BalancedPlaneGeometry
import Tridisk.Certificates.TriangleCenter

/-! From an arbitrary normalized homogeneous quadratic at the target
scalar norm to the symmetric unitary on the balanced real plane. The
five rectangular tests are explicit inputs. -/

namespace Tridisk

open scoped Matrix ENNReal
open Certificates.TriangleDerivativeChecks

theorem homogeneous_reduces_to_balanced_plane
    (hc : TriangleChecksPass) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (hSA : schurAglerNorm (quadraticPolynomial A) = 1)
    (hS : polydiskNorm (quadraticPolynomial A) ≤ ENNReal.ofReal rho) :
    ∃ (phase : Fin 3 → ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      (∀ j, ‖phase j‖ = 1) ∧ S.IsSymm ∧ S * Sᴴ = 1 ∧ t ∈ Set.Icc 0 rho ∧
      ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
        MvPolynomial.eval (fun j => phase j * z.val j) (quadraticPolynomial A) =
          (1 / 3 : ℂ) * MvPolynomial.eval (fun j : Fin 2 => Z j.castSucc) (quadraticPolynomial S) +
            ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2 := by
  have hρ : 0 ≤ rho := by linarith [rho_bounds.1]
  have hlt : ENNReal.ofReal rho < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1 : ℝ))).mpr
      (by linarith [rho_bounds.2])
  obtain ⟨W,d,t,r,hW,hd,hD,ht,hr,hm,hq,_⟩ :=
    exists_tridisk_weighted_normalForm A hA hSA (hS.trans_lt hlt)
  have huw := Matrix.mem_unitaryGroup_iff.mp hW
  have huw' := Matrix.mem_unitaryGroup_iff'.mp hW
  have hbal := weighted_form_balanced_of_scalar_le hc probeG_center_value probeGJet_center_dx
    (quadraticPolynomial A) W huw huw' d t r ht.1 ht.2 hr.1 hr.2 hd hD hm hq hS
  have htρ : t ≤ rho := (ENNReal.ofReal_le_ofReal_iff hρ).mp
    ((polydiskNorm_ge_third_takagi (quadraticPolynomial A) W huw d r t
      ⟨hr.1.le,hr.2.le⟩ ht.1 ht.2 hD hd hm hq).trans hS)
  obtain ⟨phase,S,hp,hs,hu,h⟩ := balanced_weightedForm_plane_reduction (quadraticPolynomial A)
    W huw d (fun i => (hbal i).1) (fun i => (hbal i).2) t hq
  exact ⟨phase,S,t,hp,hs,hu,⟨ht.1,htρ⟩,h⟩

end Tridisk
