import Tridisk.Homogeneous.TriangleProbeBounds
import Tridisk.Homogeneous.TriangleRectangles

/-! Conditional combination of the analytic probes and the algebraic
mass-balance argument. The torus contact construction is separate. -/

namespace Tridisk

open Certificates.TriangleDerivativeChecks

/-- If all distinguished sides have the required height and scalar
probe bounds, the Appendix A.2 tests force the uniform side and mass
vectors. Both the scalar tests and the center values are explicit. -/
theorem balanced_of_triangle_probes (hc : TriangleChecksPass)
    (hval : probeG 0 0 = rho) (hzero : (probeGJet 0 0).dx = 0)
    {a d e h : Fin 3 → ℝ}
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ e j)
    (hD : ∑ j, d j = 1) (hE : ∑ j, e j = 1)
    (ha : ∀ j, a j ^ 2 = d j * e j) (hS : ∑ j, a j ≤ 1)
    (hl : ∀ j, triangleMinSide ≤ h j)
    (hu : ∀ j, h j ≤ (∑ i, a i) - 2 * a j)
    (hp : ∀ j, probeF (h j) (a j) (d j) ≤ rho) :
    ∀ j, a j = 1/3 ∧ d j = 1/3 ∧ e j = 1/3 := by
  let S := ∑ j, a j
  let ε := 1 - S
  let x (j : Fin 3) := a j - S/3
  obtain ⟨hε, hrect⟩ := triangle_rectangles hd he hD hE ha hS
    (fun j => (hl j).trans (hu j))
  change ε ∈ epsDomain at hε
  have hmass (j : Fin 3) : d j ≤ triangleMassTarget (x j) ε := by
    obtain ⟨hH, hA, hD', hx⟩ := hrect j
    have hh : h j ∈ hDomain :=
      ⟨triangleMinSide_lower.le.trans (hl j), (hu j).trans hH.2⟩
    have hstar := triangleMassTarget_mem hx hε
    have hG := probeG_lower hc hval hzero hx hε
    have hGρ : rho ≤ probeG (x j) ε := by
      have hmul := mul_nonneg hε.1 (show 0 ≤ 3/1000 - ε/25 by linarith [hε.2])
      nlinarith only [hG, hmul]
    by_contra! hlt
    have hc' := probeF_compare hc hh hH hA hD' hstar (hu j) hlt
    have hrewrite : probeG (x j) ε =
        probeF (S - 2 * a j) (a j) (triangleMassTarget (x j) ε) := by
      dsimp only [probeG]
      have hm : (1 - ε) / 3 - 2 * x j = S - 2 * a j := by
        dsimp [ε, x]
        ring
      have ha' : (1 - ε) / 3 + x j = a j := by
        dsimp [ε, x]
        ring
      rw [hm, ha']
      rfl
    rw [hrewrite] at hGρ
    exact not_le_of_gt (hGρ.trans_lt hc') (hp j)
  have heq : S = 1 - ε := by dsimp [ε]; ring
  exact (balanced_triangle_masses (fun j => (hrect j).2.2.1.1) hD hE ha heq hε.1 hε.2
    (fun j => by simpa [x, ← heq] using hmass j)).2

end Tridisk
