import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The inverse function theorem for the augmented height map. It gives
a differentiable locus of equal-height perturbations parametrized by
the distinguished real coefficient. -/

namespace Tridisk.FreeCoordinate

open Filter
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem equalHeightCurve
    (f : X × ℝ → Y) (x : X) (L : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (h : HasStrictFDerivAt (fun p : X × ℝ => (f p,p.2)) (L : X × ℝ →L[ℝ] Y × ℝ) (x,0)) :
    ∃ g : ℝ → X × ℝ, g 0 = (x,0) ∧
      HasStrictFDerivAt g ((L.symm : Y × ℝ →L[ℝ] X × ℝ).comp
        (ContinuousLinearMap.inr ℝ Y ℝ)) 0 ∧
      ∀ᶠ t in 𝓝 0, f (g t) = f (x,0) ∧ (g t).2 = t := by
  let F : X × ℝ → Y × ℝ := fun p => (f p,p.2)
  let v : ℝ → Y × ℝ := fun t => (f (x,0),t)
  let g : ℝ → X × ℝ := fun t => h.localInverse F L (x,0) (v t)
  have hV : HasStrictFDerivAt v (ContinuousLinearMap.inr ℝ Y ℝ) 0 :=
    (hasStrictFDerivAt_const (f (x,0)) (0 : ℝ)).prodMk (hasStrictFDerivAt_id (0 : ℝ))
  have hInv : HasStrictFDerivAt (h.localInverse F L (x,0))
      (L.symm : Y × ℝ →L[ℝ] X × ℝ) (v 0) := h.to_localInverse
  refine ⟨g,h.localInverse_apply_image,hInv.comp 0 hV,?_⟩
  have hR : ∀ᶠ y in 𝓝 (v 0), F (h.localInverse F L (x,0) y) = y :=
    h.eventually_right_inverse
  filter_upwards [hV.continuousAt.tendsto.eventually hR] with t ht
  change F (g t) = (f (x,0),t) at ht
  exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩

end Tridisk.FreeCoordinate
