import Tridisk.MixedDegree.PinnedSliceRectangleSound
import Tridisk.MixedDegree.PinnedSliceGaugedChart
import Tridisk.MixedDegree.PinnedSliceComplexGain
import Tridisk.Certificates.PinnedSliceRootGrid

/-! Semantic interfaces separating the numerical rectangle checks
from the analytic conclusion. -/

namespace Tridisk.MixedDegree

open Tridisk.Certificates

/-- The bound on the unit circle of a reversed normalized slice. -/
def PinnedSliceReversedTorus (a : ℝ) (b d : ℂ) : Prop :=
  ∀ w : ℂ, ‖w‖=1 → ‖(a : ℂ)+b*w+d*w^2‖ ≤ 1

/-- Meaning of a numerical cap on the radial maximum. -/
def PinnedSliceGainCeiling (a₀ cap : ℚ) : Prop :=
  ∀ (a : ℝ) (b d : ℂ), 0 ≤ a → (a₀ : ℝ) ≤ a → PinnedSliceReversedTorus a b d →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → pinnedSliceRadialGain a b d r ≤ (cap : ℝ)

/-- Meaning of a numerical bound on the outward shift. -/
def PinnedSliceRadialShift (a₀ cap β : ℚ) : Prop :=
  ∀ (a : ℝ) (b d : ℂ), 0 ≤ a → (a₀ : ℝ) ≤ a → PinnedSliceReversedTorus a b d →
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → pinnedSliceRadialGain a b d r ≤ (cap : ℝ)) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      pinnedSliceRadialGain a b d r ≤ 11899/50000+(β : ℝ)*(1-r^2)

/-- The exact polygon parameters for one rectangle. The cap measures
the full three-chord sum (twice the script's half-chord cap). -/
structure PinnedSlicePolygonCell (R : PinnedSliceRectangle) (β : ℚ) where
  n : ℕ
  vertices : Fin n → ℂ
  Ulo : ℝ
  width : ℝ
  height : ℝ
  chordCap : ℝ
  aBound : (R.aHi : ℝ) ≤ 19/100
  shiftLo : 0 ≤ (β : ℝ)
  shiftHi : (β : ℝ) ≤ 3/125
  lensWidth : 2*(R.aHi : ℝ)+pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ) < 11/25
  uLoNonneg : 0 ≤ Ulo
  uLoBound : Ulo ≤ 2*(R.aLo : ℝ)+pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ)
  roundWidth : 8*(2*(R.aHi : ℝ)+pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ)) ≤ width^2
  roundHeight : 8*pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ) ≤ height^2
  covers : ∀ z : ℂ, (|z.re|/width+2*Ulo/width)^2+(z.im/height)^2 ≤ 1 →
    z ∈ convexHull ℝ (Set.range vertices ∪ Set.range (fun i => -vertices i))
  chords : ∀ i j k : Fin n, i ≤ j → j ≤ k →
    ‖vertices i-vertices j‖+‖vertices j-vertices k‖+‖vertices k+vertices i‖ ≤ chordCap
  strictCap : chordCap/2 < 4*(R.mLo : ℝ)

/-- The common scalar envelope on a phased chart. -/
def PinnedSliceHasEnvelope (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a : ℝ) : Prop :=
  ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ a≤C ∧ A+C≤61899/50000 ∧
    ∀ z : Torus 3, ∀ w : ℂ, ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ A+C*‖w‖^2

/-- Chart hypotheses at a particular attainable gain maximum. -/
structure PinnedSliceAdmissible
    (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a D m : ℝ) : Prop where
  aNonneg : 0 ≤ a
  deficitPos : 0 < 1-a-D
  norming : d (fun _ => 1) (fun _ => 1) = (D : ℂ)
  constantBound : ∀ z : Torus 3, ‖d z.val z.val‖ ≤ D
  torusBound : ∀ (z : Torus 3) (w : ℂ), ‖w‖=1 →
    ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ 1
  gainBound : ∀ (z : Torus 3) (w : ℂ), ‖w‖≤1 →
    pinnedSliceComplexGain a (b z.val) (d z.val z.val) w ≤ m
  gainLeast : ∀ c : ℝ, (∀ (z : Torus 3) (w : ℂ), ‖w‖≤1 →
    pinnedSliceComplexGain a (b z.val) (d z.val z.val) w ≤ c) → m ≤ c
  budget : 4*m ≤ ∑ i, ‖b (Pi.single i 1)‖

/-- A sound ceiling at a rectangle node excludes all admissible gain
values above that ceiling. -/
theorem pinnedSliceGainCeiling_sound_chart (a₀ cap : ℚ) (hc : PinnedSliceGainCeiling a₀ cap)
    (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a D m : ℝ)
    (ha : (a₀ : ℝ) ≤ a) (h : PinnedSliceAdmissible d b a D m) : m ≤ (cap : ℝ) := by
  apply h.gainLeast
  intro z w hw
  obtain ⟨u,hu,hur⟩ := exists_pinnedSlice_radial_phase w
  rw [pinnedSliceComplexGain_eq_radial _ _ _ _ _ hur]
  exact hc a _ _ h.aNonneg ha
    (norm_pinnedSlice_reversed_phase_le (d z.val z.val) (b z.val) a (h.torusBound z) u hu)
    ‖w‖ (norm_nonneg _) hw

/-- The exact radial and polygon data of a rectangle imply its envelope. -/
theorem pinnedSliceRectangle_sound_chart (R : PinnedSliceRectangle) (β : ℚ)
    (hr : PinnedSliceRadialShift R.aLo R.mHi β) (P : PinnedSlicePolygonCell R β)
    (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a D m : ℝ)
    (hbox : R.Contains a m) (h : PinnedSliceAdmissible d b a D m) :
    PinnedSliceHasEnvelope d b a := by
  obtain ⟨ha,ha',hm,hm'⟩ := hbox
  let A := 1-a-(β : ℝ)
  let C := a+11899/50000+(β : ℝ)
  refine ⟨A,C,by dsimp [A]; linarith only [P.shiftHi,ha',P.aBound],
    by dsimp [C]; linarith only [P.shiftLo,h.aNonneg],
    by dsimp [C]; linarith only [P.shiftLo],by dsimp [A,C]; linarith,?_⟩
  intro z w
  apply pinnedSlice_envelope_of_polygon_rectangle d b a D (R.aHi : ℝ) (β : ℝ)
    P.Ulo P.width P.height P.chordCap (R.mLo : ℝ)
    h.aNonneg ha' P.aBound P.shiftLo P.shiftHi h.deficitPos h.norming
    (fun u hu => h.constantBound ⟨u,hu⟩) (fun u hu => h.torusBound ⟨u,hu⟩)
    _ P.lensWidth P.uLoNonneg _ P.roundWidth P.roundHeight P.vertices P.covers P.chords
    P.strictCap _ z.val z.property w
  · intro v hv s hs
    let z' : Torus 3 := ⟨v,hv⟩
    obtain ⟨u,hu,hU⟩ := exists_pinnedSlice_radial_phase s
    have hn := norm_pinnedSlice_reversed_phase_le (d v v) (b v) a (h.torusBound z') u hu
    have hcap (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
        pinnedSliceRadialGain a (b v*u) (d v v*u^2) r ≤ (R.mHi : ℝ) := by
      have hnorm : ‖u*(r : ℂ)‖ = r := by
        rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr₀]
      have hh := h.gainBound z' (u*(r : ℂ)) (by rw [hnorm]; exact hr₁)
      rw [pinnedSliceComplexGain_eq_radial _ _ _ _ u (by rw [hnorm]),hnorm] at hh
      exact hh.trans hm'
    have hrad := hr a _ _ h.aNonneg ha hn hcap ‖s‖ (norm_nonneg s) hs
    have hh : pinnedSliceComplexGain a (b v) (d v v) s ≤
        11899/50000+(β : ℝ)*(1-‖s‖^2) := by
      rwa [pinnedSliceComplexGain_eq_radial _ _ _ _ _ hU]
    unfold pinnedSliceComplexGain at hh
    linarith only [hh]
  · exact P.uLoBound.trans (by linarith only [ha])
  · exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans h.budget

end Tridisk.MixedDegree
