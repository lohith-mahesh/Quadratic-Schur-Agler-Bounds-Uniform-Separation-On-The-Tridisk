import Tridisk.MixedDegree.PinnedSliceGainSup
import Tridisk.MixedDegree.PinnedSliceChartOperator
import Tridisk.Homogeneous.QuadraticLowerBound
import Tridisk.Foundations.TorusCoefficientBound

/-! The universal pinned-slice theorem reduced to one finite executable
certificate. No analytic inequality is assumed of an unchecked row. -/

namespace Tridisk.MixedDegree

open Tridisk.Certificates
open scoped ENNReal

/-- Numerical data and their verified interpretation for the uniform
pinned-slice bound. -/
structure PinnedSliceCompleteCertificate where
  capCheck : ℚ → ℚ → Bool
  leafCheck : PinnedSliceRectangle → ℕ → Bool
  forest : Fin 190 → Fin 25 → PinnedSliceRectangleTree
  capSound : ∀ a₀ m₀, capCheck a₀ m₀ = true → PinnedSliceGainCeiling a₀ m₀
  leafSound : ∀ R i, leafCheck R i = true →
    ∃ β : ℚ, PinnedSliceRadialShift R.aLo R.mHi β ∧ Nonempty (PinnedSlicePolygonCell R β)
  forestChecked : ∀ i j,
    (forest i j).check (11899/50000) capCheck leafCheck (pinnedSliceRootRectangle i j) = true

private theorem chart_envelope_of_large_coeff (d : PinnedSliceBilinear) (b : PinnedSliceLinear)
    (a : ℝ) (ha : 19/100 ≤ a)
    (hT : ∀ z : Torus 3, ∀ w : ℂ, ‖w‖=1 →
      ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ 1) :
    PinnedSliceHasEnvelope d b a := by
  let oneZ : Torus 3 := ⟨fun _ => 1,fun _ => norm_one⟩
  have hA := (quadraticSlice_envelope_of_largeSquare (d oneZ.val oneZ.val) (b oneZ.val) a ha (hT oneZ)).1
  exact ⟨1-a,a+11899/50000,hA,by linarith,by linarith,by linarith,
    fun z w => (quadraticSlice_envelope_of_largeSquare (d z.val z.val) (b z.val) a ha (hT z)).2 w⟩

private theorem chart_envelope_of_small_gain (d : PinnedSliceBilinear) (b : PinnedSliceLinear)
    (a D m : ℝ) (ha' : a ≤ 19/100) (hm : m ≤ 11899/50000)
    (h : PinnedSliceAdmissible d b a D m) :
    PinnedSliceHasEnvelope d b a := by
  refine ⟨1-a,a+11899/50000,by linarith,by linarith only [h.aNonneg],by linarith,
    by linarith,fun z w => ?_⟩
  have hD : 1-a-D ≤ 1-a-‖d z.val z.val‖ := by linarith only [h.constantBound z]
  have hDef : pinnedSliceDeficit (11899/50000) a 0 ≤ 1-a-D := by
    simpa [pinnedSliceDeficit] using h.deficitPos.le
  have hh := quadraticSlice_envelope_of_reversed_gain_and_deficit (d z.val z.val) (b z.val) a 0
    (1-a-D) h.aNonneg ha' le_rfl (by norm_num) (h.torusBound z) hD hDef
    (fun s hs => by
      have hr := (h.gainBound z s hs).trans hm
      unfold pinnedSliceComplexGain at hr
      linarith only [hr]) w
  simpa only [sub_zero,add_zero] using hh

/-- The numerical forest gives the complete normalized chart theorem. -/
theorem gaugedPinnedSliceBound_of_certificate (cert : PinnedSliceCompleteCertificate) :
    GaugedPinnedSliceBound := by
  intro d b a D ha hΔ hD₀ hD hT
  by_cases ha' : 19/100 ≤ a
  · exact chart_envelope_of_large_coeff d b a ha' hT
  have haSmall : a ≤ 19/100 := le_of_not_ge ha'
  obtain ⟨m,_,hmHi,had⟩ := exists_pinnedSliceAdmissible d b a D ha hΔ hD₀ hD hT
  by_cases hm : m ≤ 11899/50000
  · exact chart_envelope_of_small_gain d b a D m haSmall hm had
  let admissible (a m : ℝ) := PinnedSliceAdmissible d b a D m
  let good (a _ : ℝ) := PinnedSliceHasEnvelope d b a
  have hCap : ∀ a₀ cap, cert.capCheck a₀ cap = true →
      ∀ a m : ℝ, (a₀ : ℝ) ≤ a → admissible a m → m ≤ (cap : ℝ) :=
    fun a₀ cap hC a m ha had =>
       pinnedSliceGainCeiling_sound_chart a₀ cap (cert.capSound a₀ cap hC) d b a D m ha had
  have hLeaf : ∀ R i, cert.leafCheck R i = true →
      ∀ a m : ℝ, R.Contains a m → ((11899/50000 : ℚ) : ℝ) < m → admissible a m → good a m := by
    intro R i hi a m hR _ had
    obtain ⟨β,hβ,⟨P⟩⟩ := cert.leafSound R i hi
    exact pinnedSliceRectangle_sound_chart R β hβ P d b a D m hR had
  have hmLo : (11899/50000 : ℝ) < m := lt_of_not_ge hm
  have hg : ((11899/50000 : ℚ) : ℝ) < m := by simpa using hmLo
  exact pinnedSliceRootForest_sound (11899/50000) cert.capCheck cert.leafCheck
    admissible good hCap hLeaf cert.forest cert.forestChecked a m ha haSmall hmLo.le hmHi hg had

/-- The only remaining premise is a completed exact numerical forest. -/
theorem pinnedSliceChartBound_of_certificate (cert : PinnedSliceCompleteCertificate) :
    PinnedSliceChartBound :=
  fun d b a hT => pinnedSlice_complexChart_of_gauged (gaugedPinnedSliceBound_of_certificate cert) d b a hT

/-- A checked numerical forest certifies the universal degree-two
Schur–Agler estimate with coefficient (61899/50000). -/
theorem quadratic_schurAgler_le_of_pinned_certificate (cert : PinnedSliceCompleteCertificate)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    schurAglerNorm p ≤ ENNReal.ofReal (61899/50000 * (polydiskNorm p).toReal) :=
  quadratic_schurAgler_le_pinned_constant_of_chart (pinnedSliceChartBound_of_certificate cert) p hp

/-- The ratio form of the universal estimate. -/
theorem quadraticConstant_le_of_pinned_certificate (cert : PinnedSliceCompleteCertificate) :
    quadraticConstant ≤ ENNReal.ofReal (61899/50000) := by
  apply sSup_le
  rintro _ ⟨p,hp0,hp,rfl⟩
  have htop : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  have hzero : polydiskNorm p ≠ 0 := by
    intro hz
    apply hp0
    ext m
    have h := coefficient_norm_le_torusNorm p m
    rw [← polydiskNorm_eq_torusNorm,hz,← ENNReal.ofReal_zero,ENNReal.ofReal_le_ofReal_iff le_rfl] at h
    simpa [norm_le_zero_iff] using h
  apply (ENNReal.div_le_iff_le_mul (Or.inl hzero) (Or.inl htop)).mpr
  have hr := quadratic_schurAgler_le_of_pinned_certificate cert p hp
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 61899/50000),ENNReal.ofReal_toReal htop] at hr

end Tridisk.MixedDegree
