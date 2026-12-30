import Tridisk.FreeCoordinate.CanonicalPeakGeometry

/-! A uniform strict angular Hessian on the canonical box excludes two
different torus maximizers in that box. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates.PinnedDual Finset Set

theorem canonicalPeak_unique {u v : Fin 3 → ℝ}
    (hu : ∀ i, (peakEndpoints 2 i).Encloses peakScale (u i))
    (hv : ∀ i, (peakEndpoints 2 i).Encloses peakScale (v i))
    (hmaxu : ∀ w : Fin 3 → ℂ, (∀ i, ‖w i‖ = 1) →
      Complex.normSq (peakDatumValue w) ≤
        Complex.normSq (peakDatumValue (fun i => chart (peakRotation 2 i) (u i))))
    (hmaxv : ∀ w : Fin 3 → ℂ, (∀ i, ‖w i‖ = 1) →
      Complex.normSq (peakDatumValue w) ≤
        Complex.normSq (peakDatumValue (fun i => chart (peakRotation 2 i) (v i)))) :
    u = v := by
  by_contra hne
  let x := fun i => twoAngleDisplacement (u i) (v i)
  let z := fun i => chart (peakRotation 2 i) (u i)
  let f := fun t => Complex.normSq (angularCurve z x 0 t)
  let g := deriv f
  have hxn : x ≠ 0 := by
    intro h
    apply hne
    funext i
    apply Real.arctan_strictMono.injective
    have hi := congrFun h i
    change 2*(Real.arctan (v i)-Real.arctan (u i)) = 0 at hi
    linarith only [hi]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxn
  have hn : 0 < ∑ j, (x j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))
  have hstep (t : ℝ) : HasDerivAt g (qform (angularMatrix (angularRotate z x t)) x) t :=
    angularCurve_hasDerivAt_deriv_normSq z x t
  have hpoint (t : ℝ) (i : Fin 3) : ‖angularRotate z x t i‖ = 1 := by
    simp [angularRotate,z,norm_mul,chart_norm,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hf (t : ℝ) : f t = Complex.normSq (peakDatumValue (angularRotate z x t)) := by
    unfold f peakDatumValue angularRotate
    rw [angularCurve_agrees_with_rotated_polynomial]
  have hpath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      angularRotate z x t = fun i => chart (peakRotation 2 i) (chartAngularSegment (u i) (v i) t) :=
    funext fun i => (chartAngularSegment_eval (peakRotation 2 i) ht).symm
  have hmax₀ : IsLocalMax f 0 := Filter.Eventually.of_forall fun t => by
    rw [hf t,hf 0,hpath 0 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)]
    simpa [chartAngularSegment,Real.tan_arctan] using hmaxu _ (hpoint t)
  have hmax₁ : IsLocalMax f 1 := Filter.Eventually.of_forall fun t => by
    rw [hf t,hf 1,hpath 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)]
    simpa [chartAngularSegment,Real.tan_arctan] using hmaxv _ (hpoint t)
  obtain ⟨s,hs,hder⟩ := exists_deriv_eq_slope g (show (0 : ℝ) < 1 by norm_num)
    (fun t _ => (hstep t).continuousAt.continuousWithinAt)
    (fun t _ => (hstep t).differentiableAt.differentiableWithinAt)
  let w := fun i => chartAngularSegment (u i) (v i) s
  have hw (i : Fin 3) : (peakEndpoints 2 i).Encloses peakScale (w i) :=
    (peakEndpoints_contains_iff 2 i _).2
      (chartAngularSegment_mem ((peakEndpoints_contains_iff 2 i _).1 (hu i))
        ((peakEndpoints_contains_iff 2 i _).1 (hv i)) ⟨hs.1.le,hs.2.le⟩)
  have hb := angularMatrix_peak_strict 2 w x hw
  rw [← hpath s ⟨hs.1.le,hs.2.le⟩,← (hstep s).deriv,hder] at hb
  have hzero₀ : g 0 = 0 := hmax₀.deriv_eq_zero
  have hzero₁ : g 1 = 0 := hmax₁.deriv_eq_zero
  rw [hzero₀,hzero₁,sub_zero,zero_div] at hb
  linarith only [hb,hn]

end Tridisk.FreeCoordinate
