import Tridisk.Homogeneous.HomogeneousComparison
import Tridisk.Homogeneous.HomogeneousBalancedReduction
import Tridisk.Homogeneous.BalancedSpectrumReduction
import Tridisk.Homogeneous.BalancedPhaseReduction

/-! Assemble the geometric and scalar steps of the normalized equality
argument. The scalar tests enter only through their abstract conclusions. -/

namespace Tridisk

open scoped Matrix ENNReal
open Certificates.TriangleDerivativeChecks Certificates.BalancedPlane

def BalancedPhaseRigidity : Prop :=
  ∀ (θ : ℝ) (ν l : ℂ), ‖ν‖ = 1 → ‖l‖ ≤ 1 →
    (∀ z : Torus 3, ‖planeForm θ ν l z.val‖ ≤ rho) → ν = 1 ∧ l = (lambdaStar : ℂ)

theorem normalized_homogeneous_rigidity_of_tests
    (hc : TriangleChecksPass) (hp : BalancedPhaseRigidity) : NormalizedHomogeneousRigidity := by
  intro A hA hSA hS
  let p := quadraticPolynomial A
  obtain ⟨phase,S,t,hphase,hSs,hSu,ht,hpEval⟩ :=
    homogeneous_reduces_to_balanced_plane hc A hA hSA hS
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by linarith [rho_bounds.2])⟩
  obtain ⟨a,b,η,φ,l,hab,hη,hφ,hl,h⟩ :=
    balanced_planeForm_rotation p phase S hSs hSu t ht' hpEval
  obtain ⟨θ,ha,hb⟩ := balanced_circle_angle a b hab
  have hform (z : Torus 3) :
      MvPolynomial.eval (fun j => phase j * z.val j) p = η * planeForm θ φ l z.val := by
    have hz := h z
    simp only [balancedPlaneBasis_firstCoordinate, balancedPlaneBasis_secondCoordinate] at hz
    rw [hz,planeForm,planeU,planeV,V,ha,hb]
    ring
  have hn (z : Torus 3) : ‖planeForm θ φ l z.val‖ ≤ rho := by
    let v : Torus 3 := ⟨fun j => phase j * z.val j, fun j => by
      rw [norm_mul,hphase,z.property,mul_one]⟩
    have H := triangle_scalar_at_most_rho hS v
    change ‖MvPolynomial.eval (fun j => phase j * z.val j) p‖ ≤ rho at H
    rwa [hform,norm_mul,hη,one_mul] at H
  obtain ⟨rfl,rfl⟩ := hp θ φ l hφ hl hn
  exact balanced_rigid_form_recovers_orbit p phase hphase η hη θ hform

end Tridisk
