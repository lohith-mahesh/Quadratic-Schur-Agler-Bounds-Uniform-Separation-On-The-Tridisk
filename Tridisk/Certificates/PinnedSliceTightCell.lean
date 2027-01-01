import Tridisk.Certificates.PinnedSliceTightPolygonHull
import Tridisk.MixedDegree.PinnedSliceCellBound
import Tridisk.MixedDegree.PinnedSliceDeficit
import Tridisk.Certificates.PinnedSliceTightRadial
import Tridisk.MixedDegree.PinnedSliceRadialEnclosure
import Tridisk.MixedDegree.PinnedSliceRecomposition

/-! Apply the exact tangent and three-chord certificate at the tightest
polygon cell, including its outward rescaling. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- The tightest polygon cell excludes the relevant coefficient budget,
provided that the deficit is at most the certified upper endpoint. -/
theorem pinnedSliceTightCell_coeffBudget_lt
    (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a D : ℝ)
    (ha₀ : 201/2000 ≤ a) (ha₁ : a ≤ 101/1000)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (h : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∀ w : ℂ, ‖w‖ = 1 →
      ‖d z z + b z*w + (a : ℂ)*w^2‖ ≤ 1)
    (hΔ : 0 < 1-a-D)
    (he : 1-a-D ≤ 5170729910794875/389781018909129991) :
    (∑ i, ‖b (Pi.single i 1)‖) < (4 : ℝ)*(6087/25000) := by
  let e : ℝ := 5170729910794875/389781018909129991
  let Ulo : ℝ := 83516714711530003191/389781018909129991000
  let A : ℝ := 131229793/100000000
  let B : ℝ := 16288481/50000000
  let W := chordRationalPoint ∘ pinnedSliceTightPolygonVertices
  have hbound : (∑ i, ‖b (Pi.single i 1)‖) ≤ 194783997 / 200000000 := by
    have hW (z : ℂ) (hz : (|z.re|/A+2*Ulo/A)^2+(z.im/B)^2 ≤ 1) :
        z ∈ convexHull ℝ (Set.range W ∪ Set.range (fun i => -W i)) := by
      exact pinnedSliceTightPolygon_mem_convexHull z hz
    have hcap (i j k : Fin 10) (hij : i ≤ j) (hjk : j ≤ k) :
        ‖W i-W j‖+‖W j-W k‖+‖W k+W i‖ ≤ 194783997 / 100000000 := by
      have ht := pinnedSliceTightPolygon_half_chord_sum_le hij hjk
      change (‖W i-W j‖+‖W j-W k‖+‖W k+W i‖)/2 ≤ _ at ht
      linarith only [ht]
    have hL : Ulo ≤ 2*a+e := by norm_num [Ulo,e] <;> linarith
    have hU : 2*a+e < 11/25 := by norm_num [e] <;> linarith
    have hA : 8*(2*a+e) ≤ A^2 := by norm_num [A,e] <;> linarith
    have hh := pinnedSliceCoeffBudget_of_polygon_cell d b a D e Ulo A B _ hd h
      (by linarith only [ha₀]) hΔ he (by norm_num [e]) hU
      (by norm_num [Ulo]) hL hA (by norm_num [e,B]) W hW hcap
    have hr : ((194783997 : ℝ)/100000000)/2 = 194783997/200000000 := by norm_num
    rw [hr] at hh
    exact hh
  exact hbound.trans_lt (by norm_num)

/-- In the tight row the chord cap rules out an interior failure as
soon as the radial cover supplies this row's stated shift bound. -/
theorem pinnedSliceTightCell_deficit_le
    (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a D β : ℝ)
    (ha₀ : 201/2000 ≤ a) (ha₁ : a ≤ 101/1000)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (h : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∀ w : ℂ, ‖w‖ = 1 →
      ‖d z z + b z*w + (a : ℂ)*w^2‖ ≤ 1)
    (hΔ : 0 < 1-a-D) (hβ : 0 ≤ β) (hb : β ≤ 573825/74719216)
    (hbudget : (4 : ℝ)*(6087/25000) ≤ ∑ i, ‖b (Pi.single i 1)‖) :
    pinnedSliceDeficit (11899/50000) a β ≤ 1-a-D := by
  by_contra! hE
  have hm := pinnedSliceDeficit_mono (11899/50000) a (101/1000) β (573825/74719216)
    (by norm_num) (by linarith only [ha₀]) ha₁ (by norm_num) hβ hb (by norm_num)
  have he : pinnedSliceDeficit (11899/50000) (101/1000) (573825/74719216) =
      (5170729910794875/389781018909129991 : ℝ) := by
    norm_num [pinnedSliceDeficit]
  rw [he] at hm
  have hv := pinnedSliceTightCell_coeffBudget_lt d b a D ha₀ ha₁ hd h hΔ (hE.le.trans hm)
  exact (not_lt_of_ge hbudget) hv

/-- The exact tight-row cap gives an envelope for every complex
distinguished-coordinate value, with no numerical hypothesis on the
radial shift. The positive deficit case uses the tangent polygon. -/
theorem pinnedSliceTightCell_envelope
    (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a D : ℝ)
    (ha₀ : 201/2000 ≤ a) (ha₁ : a ≤ 101/1000)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (h : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∀ w : ℂ, ‖w‖ = 1 →
      ‖d z z + b z*w + (a : ℂ)*w^2‖ ≤ 1)
    (hΔ : 0 < 1-a-D)
    (hmax : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖=1) → ‖d z z‖ ≤ D)
    (hbudget : (4 : ℝ)*(6087/25000) ≤ ∑ i, ‖b (Pi.single i 1)‖)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) (w : ℂ) :
    ‖d z z+b z*w+(a : ℂ)*w^2‖ ≤
      (1-a-573825/74719216)+(a+11899/50000+573825/74719216)*‖w‖^2 := by
  let β : ℝ := 573825/74719216
  let Δ : ℝ := 1-a-D
  have hb₀ : 0 ≤ β := by norm_num [β]
  have hb₁ : β ≤ 3/125 := by norm_num [β]
  have ha : 0 ≤ a := by linarith only [ha₀]
  have ha' : a ≤ 19/100 := by linarith only [ha₁]
  have hΔ' : Δ ≤ 1-a-‖d z z‖ := by
    have hh := hmax z hz
    dsimp only [Δ]
    linarith only [hh]
  have hc := pinnedSliceTightCell_deficit_le d b a D β ha₀ ha₁ hd h hΔ hb₀ le_rfl hbudget
  apply quadraticSlice_envelope_of_reversed_gain_and_deficit (d z z) (b z) a β Δ
    ha ha' hb₀ hb₁ (h z hz) hΔ' hc _ w
  intro u hu
  obtain ⟨t,ht,he⟩ : ∃ t : ℂ, ‖t‖=1 ∧ t*(‖u‖ : ℂ)=u := by
    by_cases hu0 : u=0
    · exact ⟨1,by simp,by simp [hu0]⟩
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      refine ⟨u/(‖u‖ : ℂ),?_,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')⟩
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_self hpos.ne']
  have hrev := norm_pinnedSlice_reversed_phase_le (d z z) (b z) a (h z hz) t ht
  have hr := pinnedSliceTightRadialGain_le a (b z*t) (d z z*t^2) ‖u‖ ha₀ (norm_nonneg _) hu hrev
  unfold pinnedSliceRadialGain at hr
  rw [show (a : ℂ)+b z*t*(‖u‖ : ℂ)+d z z*t^2*(‖u‖ : ℂ)^2 =
    (a : ℂ)+b z*u+d z z*u^2 by
      calc
        _ = (a : ℂ)+b z*(t*(‖u‖ : ℂ))+d z z*(t*(‖u‖ : ℂ))^2 := by ring
        _ = _ := by rw [he]] at hr
  dsimp only [β]
  linarith only [hr]

end Tridisk.Certificates
