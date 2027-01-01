import Tridisk.MixedDegree.PinnedSliceCertificateInterface

/-! The least upper bound of the reversed gain fits in the numerical
rectangle domain. Attainment is not needed for the cell argument. -/

namespace Tridisk.MixedDegree

private def pinnedSliceGainSet (d : PinnedSliceBilinear) (b : PinnedSliceLinear)
    (a : ℝ) : Set ℝ :=
  { x | ∃ (z : Torus 3) (w : ℂ), ‖w‖ ≤ 1 ∧ pinnedSliceComplexGain a (b z.val) (d z.val z.val) w = x }

/-- Existence of the least reversed-gain cap, and the affine budget
needed by the polygon contradiction. -/
theorem exists_pinnedSliceAdmissible (d : PinnedSliceBilinear) (b : PinnedSliceLinear)
    (a D : ℝ) (ha : 0 ≤ a) (hΔ : 0 < 1-a-D)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (hD : ∀ z : Torus 3, ‖d z.val z.val‖ ≤ D)
    (hT : ∀ (z : Torus 3) (w : ℂ), ‖w‖=1 →
      ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ 1) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1/4 ∧ PinnedSliceAdmissible d b a D m := by
  let B := ∑ i, ‖b (Pi.single i 1)‖
  let oneZ : Torus 3 := ⟨fun _ => 1,fun _ => norm_one⟩
  obtain ⟨zB,hBz⟩ := exists_pinnedSlice_linear_budget_point b
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hB1 : B ≤ 1 := by
    rw [← show ‖b zB.val‖=B from hBz]
    exact norm_linearCoefficient_le_one_of_torus (d zB.val zB.val) (b zB.val) (a : ℂ) (hT zB)
  have hZero : 0 ∈ pinnedSliceGainSet d b a := by
    refine ⟨oneZ,0,by simp,?_⟩
    simp [pinnedSliceComplexGain,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hupper : ∀ m ∈ pinnedSliceGainSet d b a, m ≤ B/4 := by
    rintro m ⟨z,w,hw,rfl⟩
    have hf : ‖w‖*(1-‖w‖) ≤ (1/4 : ℝ) := by
      nlinarith only [sq_nonneg (‖w‖-1/2)]
    calc
      _ ≤ ‖w‖*(1-‖w‖)*‖b z.val‖ :=
        pinnedSliceComplexGain_le_radiusProduct a _ _ ha (hT z) w hw
      _ ≤ ‖w‖*(1-‖w‖)*B :=
        mul_le_mul_of_nonneg_left (pinnedSlice_linear_torus_le_budget b z)
          (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hw))
      _ ≤ (1/4 : ℝ)*B := mul_le_mul_of_nonneg_right hf hB0
      _ = _ := by ring
  let m := sSup (pinnedSliceGainSet d b a)
  have hne : (pinnedSliceGainSet d b a).Nonempty := ⟨0,hZero⟩
  have hbdd : BddAbove (pinnedSliceGainSet d b a) := ⟨B/4,hupper⟩
  have hm : m ≤ B/4 := csSup_le hne hupper
  refine ⟨m,le_csSup hbdd hZero,(hm.trans (by linarith only [hB1])),?_⟩
  refine ⟨ha,hΔ,hd,hD,hT,?_,?_,?_⟩
  · intro z w hw
    exact le_csSup hbdd ⟨z,w,hw,rfl⟩
  · intro c hc
    apply csSup_le hne
    rintro m' ⟨z,w,hw,rfl⟩
    exact hc z w hw
  · change 4*m ≤ B
    linarith only [hm]

end Tridisk.MixedDegree
