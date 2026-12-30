import Tridisk.ContactGeometry.ExtremeContactJet
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! An extreme point in the standard convex-geometric sense satisfies
the two-sided perturbation criterion used by the contact argument. -/

namespace Tridisk.ContactGeometry

open Set

def scalarQuadraticBall : Set (Polynomial 3) :=
  {p | p.totalDegree≤2 ∧ polydiskNorm p≤1}

/-- The manuscript’s midpoint characterization follows from the usual
open-segment definition of an extreme point. -/
theorem isScalarQuadraticExtreme_of_mem_extremePoints {p : Polynomial 3}
    (hp : p∈scalarQuadraticBall.extremePoints ℝ) : IsScalarQuadraticExtreme p := by
  obtain ⟨hp,hExt⟩ := mem_extremePoints_iff_left.mp hp
  refine ⟨hp.1,hp.2,?_⟩
  intro h ε hh hε hPlus hMinus
  let u := p+(ε:ℂ)•h
  let v := p+((-ε:ℝ):ℂ)•h
  have hDeg (t : ℂ) : (p+t•h).totalDegree≤2 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le hp.1 ((MvPolynomial.totalDegree_smul_le _ _).trans hh))
  have hSeg : p∈openSegment ℝ u v := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    have hUV : u+v=p+p := by
      simp only [u,v,Complex.ofReal_neg,neg_smul]
      abel
    rw [← smul_add,hUV,smul_add,← add_smul]
    norm_num
  have hEq : u=p := hExt u ⟨hDeg _,hPlus⟩ v ⟨hDeg _,hMinus⟩ hSeg
  have hPert : (ε:ℂ)•h=0 :=
    add_left_cancel (show p+(ε:ℂ)•h=p+0 by simpa [u] using hEq)
  exact (smul_eq_zero.mp hPert).resolve_left (Complex.ofReal_ne_zero.mpr hε.ne')

end Tridisk.ContactGeometry
