import Tridisk.MixedDegree.PinnedSliceSignedSums
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Convex.Jensen

/-! Projection integral and cyclic chord bound for the pinned slice zonotope. -/

namespace Tridisk.MixedDegree

open MeasureTheory
open scoped BigOperators

private noncomputable def normalProjection (t : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  Real.cos t • Complex.reLm + Real.sin t • Complex.imLm

private theorem normalProjection_apply (t : ℝ) (z : ℂ) :
    normalProjection t z = Real.cos t*z.re + Real.sin t*z.im := rfl

private theorem abs_normalProjection_eq (t : ℝ) (z : ℂ) :
    |normalProjection t z| = ‖z‖ * |Real.cos (t-z.arg)| := by
  have he : normalProjection t z = ‖z‖ * Real.cos (t-z.arg) := by
    rw [normalProjection_apply,Real.cos_sub,← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]
    ring
  rw [he,abs_mul,abs_of_nonneg (norm_nonneg z)]

private theorem integral_abs_cos_on_period :
    (∫ t in (-Real.pi/2)..(Real.pi/2), |Real.cos t|) = 2 := by
  calc
    _ = ∫ t in (-Real.pi/2)..(Real.pi/2), Real.cos t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (by
        simpa only [neg_div] using ht))
    _ = _ := by rw [integral_cos, show -Real.pi/2 = -(Real.pi/2) by ring,
      Real.sin_neg,Real.sin_pi_div_two]; norm_num

/-- Integrating absolute projections over half a revolution recovers twice
the Euclidean length. -/
theorem integral_abs_normalProjection (z : ℂ) :
    (∫ t in (0 : ℝ)..Real.pi, |normalProjection t z|) = 2*‖z‖ := by
  simp_rw [abs_normalProjection_eq,intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun t => |Real.cos t|) Real.pi := by
    intro x
    simp only [Real.cos_add_pi,abs_neg]
  have hs := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := Real.pi)
    (fun t : ℝ => |Real.cos t|) z.arg
  rw [hs,zero_sub]
  have ha := hper.intervalIntegral_add_eq (-z.arg) (-Real.pi/2)
  rw [show -z.arg+Real.pi = Real.pi-z.arg by ring,
    show -Real.pi/2+Real.pi = Real.pi/2 by ring,integral_abs_cos_on_period] at ha
  rw [ha,mul_comm]

private theorem continuous_abs_normalProjection (z : ℂ) :
    Continuous (fun t => |normalProjection t z|) := by
  simp_rw [normalProjection_apply]
  fun_prop

private theorem two_abs_le_cyclic_chords (x y z : ℝ) (i : Fin 3) :
    2*|![x,y,z] i| ≤ |x-y|+|y-z|+|z+x| := by
  fin_cases i
  · change 2*|x| ≤ _
    rw [show 2*|x| = |(x-y)+(y-z)+(z+x)| by
      rw [show (x-y)+(y-z)+(z+x) = 2*x by ring, abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  · change 2*|y| ≤ _
    rw [show 2*|y| = |(-(x-y))+(y-z)+(z+x)| by
      rw [show (-(x-y))+(y-z)+(z+x) = 2*y by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]]
    exact (abs_add_le _ _).trans (add_le_add_right (by simpa only [abs_neg] using abs_add_le (-(x-y)) (y-z)) _)
  · change 2*|z| ≤ _
    rw [show 2*|z| = |(-(x-y))+(-(y-z))+(z+x)| by
      rw [show (-(x-y))+(-(y-z))+(z+x) = 2*z by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]]
    exact (abs_add_le _ _).trans (add_le_add_right (by simpa only [abs_neg] using abs_add_le (-(x-y)) (-(y-z))) _)

/-- Cyclic chord bound for the sum of three generator lengths. No ordering
assumption is needed for the inequality; the shortest cycle is most useful. -/
theorem sum_norm_le_half_cyclic_chords (v P : Fin 3 → ℂ)
    (h : ∀ l : ℂ →ₗ[ℝ] ℝ, ∃ i, |l (P i)| = ∑ j, |l (v j)|) :
    ∑ j, ‖v j‖ ≤ (‖P 0-P 1‖+‖P 1-P 2‖+‖P 2+P 0‖)/2 := by
  have hi (t : ℝ) :
      2*(∑ j, |normalProjection t (v j)|) ≤
        |normalProjection t (P 0-P 1)| + |normalProjection t (P 1-P 2)| +
        |normalProjection t (P 2+P 0)| := by
    obtain ⟨i,hi⟩ := h (normalProjection t)
    rw [← hi]
    have hv : ![normalProjection t (P 0),normalProjection t (P 1),normalProjection t (P 2)] i =
        normalProjection t (P i) := by fin_cases i <;> rfl
    simpa only [hv,map_sub,map_add] using
      two_abs_le_cyclic_chords (normalProjection t (P 0)) (normalProjection t (P 1))
        (normalProjection t (P 2)) i
  have he (z : ℂ) : IntervalIntegrable (fun t => |normalProjection t z|) volume 0 Real.pi :=
    (continuous_abs_normalProjection z).intervalIntegrable _ _
  have hA : IntervalIntegrable (fun t => ∑ j, |normalProjection t (v j)|) volume 0 Real.pi := by
    simp_rw [Fin.sum_univ_three]
    exact ((he _).add (he _)).add (he _)
  have hR := intervalIntegral.integral_mono_on Real.pi_pos.le (hA.const_mul 2)
    (((he (P 0-P 1)).add (he (P 1-P 2))).add (he (P 2+P 0))) (fun t _ => hi t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((he _).add (he _)) (he _),
    intervalIntegral.integral_add (he _) (he _)] at hR
  simp_rw [Fin.sum_univ_three] at hR ⊢
  rw [intervalIntegral.integral_add ((he _).add (he _)) (he _),
    intervalIntegral.integral_add (he _) (he _)] at hR
  simp only [integral_abs_normalProjection] at hR
  linarith only [hR]

/-- The integrated support radius of three antipodal pairs. For a
three-generator zonotope this equals twice the sum of generator lengths. -/
noncomputable def pinnedSliceSupportRadius (P : Fin 3 → ℂ) (t : ℝ) : ℝ :=
  max |normalProjection t (P 0)| (max |normalProjection t (P 1)| |normalProjection t (P 2)|)

/-- Half-turn integrated support of the three antipodal pairs. -/
noncomputable def pinnedSliceIntegratedSupport (P : Fin 3 → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, pinnedSliceSupportRadius P t

private theorem continuous_pinnedSliceSupportRadius (P : Fin 3 → ℂ) :
    Continuous (pinnedSliceSupportRadius P) := by
  unfold pinnedSliceSupportRadius
  exact (continuous_abs_normalProjection _).max
    ((continuous_abs_normalProjection _).max (continuous_abs_normalProjection _))

private theorem abs_projection_le_supportRadius (P : Fin 3 → ℂ) (t : ℝ) (i : Fin 3) :
    |normalProjection t (P i)| ≤ pinnedSliceSupportRadius P t := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Integrated support is monotone under inclusion of the antipodal pairs. -/
theorem pinnedSliceIntegratedSupport_mono_of_antipodal_inclusion (P R : Fin 3 → ℂ)
    (h : ∀ i, ∃ j, P i=R j ∨ P i= -R j) :
    pinnedSliceIntegratedSupport P ≤ pinnedSliceIntegratedSupport R := by
  unfold pinnedSliceIntegratedSupport
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_pinnedSliceSupportRadius P).intervalIntegrable _ _)
    ((continuous_pinnedSliceSupportRadius R).intervalIntegrable _ _)
  intro t _
  have hI (i : Fin 3) : |normalProjection t (P i)| ≤ pinnedSliceSupportRadius R t := by
    obtain ⟨j,hj|hj⟩ := h i
    · rw [hj]
      exact abs_projection_le_supportRadius _ _ _
    · rw [hj,map_neg,abs_neg]
      exact abs_projection_le_supportRadius _ _ _
  exact max_le (hI 0) (max_le (hI 1) (hI 2))

theorem convexOn_pinnedSliceIntegratedSupport :
    ConvexOn ℝ Set.univ pinnedSliceIntegratedSupport := by
  refine ⟨convex_univ, fun P _ R _ a b ha hb _ => ?_⟩
  have hi (P : Fin 3 → ℂ) :=
    (continuous_pinnedSliceSupportRadius P).intervalIntegrable (μ := volume) 0 Real.pi
  unfold pinnedSliceIntegratedSupport
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi P).const_mul a) ((hi R).const_mul b)]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le (hi _) (((hi P).const_mul a).add
    ((hi R).const_mul b))
  intro t _
  have hpoint (i : Fin 3) :
      |normalProjection t ((a • P + b • R) i)| ≤
        a*pinnedSliceSupportRadius P t+b*pinnedSliceSupportRadius R t := by
    change |normalProjection t (a • P i + b • R i)| ≤ _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_projection_le_supportRadius P t i) ha)
        (mul_le_mul_of_nonneg_left (abs_projection_le_supportRadius R t i) hb))
  exact max_le (hpoint 0) (max_le (hpoint 1) (hpoint 2))

theorem pinnedSliceIntegratedSupport_le_cyclic_chords (P : Fin 3 → ℂ) :
    pinnedSliceIntegratedSupport P ≤ ‖P 0-P 1‖+‖P 1-P 2‖+‖P 2+P 0‖ := by
  have hi (z : ℂ) :=
    (continuous_abs_normalProjection z).intervalIntegrable (μ := volume) 0 Real.pi
  have hp := (continuous_pinnedSliceSupportRadius P).intervalIntegrable (μ := volume) 0 Real.pi
  have ht (t : ℝ) : 2*pinnedSliceSupportRadius P t ≤
      |normalProjection t (P 0-P 1)|+|normalProjection t (P 1-P 2)|+|normalProjection t (P 2+P 0)| := by
    rw [pinnedSliceSupportRadius, mul_max_of_nonneg _ _ (by norm_num),
      mul_max_of_nonneg _ _ (by norm_num)]
    refine max_le_iff.2 ⟨?_,max_le_iff.2 ⟨?_,?_⟩⟩
    · simpa only [map_sub,map_add] using (two_abs_le_cyclic_chords
        (normalProjection t (P 0)) (normalProjection t (P 1)) (normalProjection t (P 2)) 0)
    · simpa only [map_sub,map_add] using (two_abs_le_cyclic_chords
        (normalProjection t (P 0)) (normalProjection t (P 1)) (normalProjection t (P 2)) 1)
    · simpa only [map_sub,map_add] using (two_abs_le_cyclic_chords
        (normalProjection t (P 0)) (normalProjection t (P 1)) (normalProjection t (P 2)) 2)
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le (hp.const_mul 2)
    (((hi (P 0-P 1)).add (hi (P 1-P 2))).add (hi (P 2+P 0))) (fun t _ => ht t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hi _).add (hi _)) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at h
  simp only [integral_abs_normalProjection] at h
  unfold pinnedSliceIntegratedSupport
  linarith only [h]

/-- Reduction from three generators in a convex polygon to a finite bound
on integrated supports of its vertex triples. -/
theorem sum_norm_le_half_of_signedSums_mem_convexHull (v : Fin 3 → ℂ) (V : Set ℂ) (M : ℝ)
    (hv : ∀ s : Fin 3 → ℝ, (∀ j, s j=1 ∨ s j= -1) → (∑ j, s j • v j) ∈ convexHull ℝ V)
    (hV : ∀ P : Fin 3 → ℂ, (∀ i, P i ∈ V) → pinnedSliceIntegratedSupport P ≤ M) :
    (∑ j, ‖v j‖) ≤ M/2 := by
  obtain ⟨P,hP,hproj⟩ := exists_three_signedSums_of_complex_generators v
  have hpHull : P ∈ convexHull ℝ ((Set.univ : Set (Fin 3)).pi fun _ => V) := by
    rw [convexHull_pi]
    intro i _
    obtain ⟨s,hs,he⟩ := hP i
    rw [he]
    exact hv _ hs
  obtain ⟨R,hR,hPR⟩ := convexOn_pinnedSliceIntegratedSupport.exists_ge_of_mem_convexHull
    (Set.subset_univ _) hpHull
  have hM := hPR.trans (hV R (fun i => hR i (Set.mem_univ _)))
  have hi (z : ℂ) :=
    (continuous_abs_normalProjection z).intervalIntegrable (μ := volume) 0 Real.pi
  have hsum : IntervalIntegrable (fun t => ∑ j, |normalProjection t (v j)|) volume 0 Real.pi := by
    simp_rw [Fin.sum_univ_three]
    exact ((hi _).add (hi _)).add (hi _)
  have hh := intervalIntegral.integral_mono_on Real.pi_pos.le hsum
    ((continuous_pinnedSliceSupportRadius P).intervalIntegrable (μ := volume) 0 Real.pi)
    (fun t _ => by
      obtain ⟨i,hi⟩ := hproj (normalProjection t)
      rw [← hi]
      exact abs_projection_le_supportRadius P t i)
  simp_rw [Fin.sum_univ_three] at hh ⊢
  rw [intervalIntegral.integral_add ((hi _).add (hi _)) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at hh
  simp only [integral_abs_normalProjection] at hh
  change pinnedSliceIntegratedSupport P ≤ M at hM
  unfold pinnedSliceIntegratedSupport at hM
  linarith only [hh,hM]

end Tridisk.MixedDegree
