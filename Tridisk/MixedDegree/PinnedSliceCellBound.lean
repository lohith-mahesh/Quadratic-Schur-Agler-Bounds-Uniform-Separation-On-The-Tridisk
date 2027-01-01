import Tridisk.MixedDegree.PinnedSliceLensScale
import Tridisk.MixedDegree.PinnedSliceSignProbe
import Tridisk.MixedDegree.PinnedSliceVertexTriples

/-! Soundness of one polygon cell: torus probes, larger deficit, a rational
outer polygon and a finite three-chord cap yield a coefficient bound. -/

namespace Tridisk.MixedDegree

open Complex

private theorem pinnedSlice_bound_horizontal_from_lens (x y U Δ : ℝ)
    (hU : 0 < U) (hΔ : 0 < Δ)
    (h : (x+2*U)^2/(8*U)+y^2/(8*Δ) ≤ 1) :
    0 ≤ pinnedSliceLensSlack x U ∧ y^2 ≤ 8*Δ*pinnedSliceLensSlack x U := by
  have hE : 1-(x+2*U)^2/(8*U) = pinnedSliceLensSlack x U := by
    unfold pinnedSliceLensSlack
    field_simp [hU.ne']
    <;> ring
  have H : y^2/(8*Δ) ≤ pinnedSliceLensSlack x U := by rw [← hE]; linarith only [h]
  exact ⟨(by positivity : 0 ≤ y^2/(8*Δ)).trans H,
    (div_le_iff₀ (show 0 < 8*Δ by positivity)).1 H |>.trans_eq (by ring)⟩

private theorem pinnedSlice_lens_of_bound_vertical (x y U Δ : ℝ)
    (hU : 0 < U) (hΔ : 0 < Δ)
    (h : y^2 ≤ 8*Δ*pinnedSliceLensSlack x U) :
    (x+2*U)^2/(8*U)+y^2/(8*Δ) ≤ 1 := by
  have hE : 1-(x+2*U)^2/(8*U) = pinnedSliceLensSlack x U := by
    unfold pinnedSliceLensSlack
    field_simp [hU.ne']
    <;> ring
  have H : y^2/(8*Δ) ≤ pinnedSliceLensSlack x U :=
    (div_le_iff₀ (by positivity : 0 < 8*Δ)).2 (h.trans_eq (by ring))
  rw [← hE] at H
  linarith only [H]

/-- A polygon chart bounds the sum of the affine coefficients from a
certified radius and a three-chord cap. The finite cover supplies the choices
of (e,U_l,A,B) and the polygon vertices. -/
theorem pinnedSliceCoeffBudget_of_polygon_cell {n : ℕ}
    (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a D e Ulo A B M : ℝ)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (h : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → ∀ w : ℂ, ‖w‖ = 1 →
      ‖d z z + b z*w + (a : ℂ)*w^2‖ ≤ 1)
    (ha : 0 ≤ a) (hΔ : 0 < 1-a-D)
    (he : 1-a-D ≤ e) (he' : e ≤ 3/50) (hV : 2*a+e < 11/25)
    (hUlo : 0 ≤ Ulo) (hUlo' : Ulo ≤ 2*a+e)
    (hA' : 8*(2*a+e) ≤ A^2) (hB' : 8*e ≤ B^2)
    (W : Fin n → ℂ)
    (hW : ∀ z : ℂ, (|z.re|/A+2*Ulo/A)^2+(z.im/B)^2 ≤ 1 →
      z ∈ convexHull ℝ (Set.range W ∪ Set.range (fun i => -W i)))
    (hcap : ∀ i j k : Fin n, i ≤ j → j ≤ k →
      ‖W i-W j‖+‖W j-W k‖+‖W k+W i‖ ≤ M) :
    (∑ i, ‖b (Pi.single i 1)‖) ≤ M/2 := by
  let Δ := 1-a-D
  let U := 2*a+Δ
  let V := 2*a+e
  let v (i : Fin 3) := b (Pi.single i 1)
  change (∑ i, ‖v i‖) ≤ M/2
  apply sum_norm_le_half_of_ordered_vertex_chords v W M _ hcap
  intro σ hσ
  have hvec : (∑ i, (σ i : ℂ) • (Pi.single i 1 : Fin 3 → ℂ)) = (fun i => (σ i : ℂ)) := by
    classical
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hvσ : (∑ i, σ i • v i) = b (fun i => (σ i : ℂ)) := by
    rw [← hvec, map_sum]
    simp only [map_smul,v,Complex.real_smul,smul_eq_mul]
  let z := b (fun i => (σ i : ℂ))
  rw [hvσ]
  apply hW
  change (|z.re|/A+2*Ulo/A)^2+(z.im/B)^2 ≤ 1
  rw [← add_div]
  have hposU : 0 < U := by dsimp [U,Δ]; linarith
  have hposV : 0 < V := by dsimp [V,Δ]; linarith
  have hpose : 0 < e := hΔ.trans_le he
  have hUlt : U < 11/25 := (show U ≤ V by dsimp only [U,V,Δ]; linarith).trans_lt hV
  have hlens := pinnedSliceLens_of_torus_signs d b a D hd h σ hσ hΔ hposU hUlt
  have hslack := pinnedSlice_bound_horizontal_from_lens |z.re| z.im U Δ hposU hΔ hlens
  have hmono := pinnedSliceLensSlack_mul_mono |z.re| a Δ e (abs_nonneg _) hΔ.le he he'
    hposU hV.le hslack.1
  have hvert : z.im^2 ≤ 8*e*pinnedSliceLensSlack |z.re| V := by
    have hh := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith only [hh,hslack.2]
  exact pinnedSliceLens_rescale _ _ V e Ulo A B (abs_nonneg _) hposV hpose hUlo hUlo' hA' hB'
    (pinnedSlice_lens_of_bound_vertical _ _ V e hposV hpose hvert)

end Tridisk.MixedDegree
