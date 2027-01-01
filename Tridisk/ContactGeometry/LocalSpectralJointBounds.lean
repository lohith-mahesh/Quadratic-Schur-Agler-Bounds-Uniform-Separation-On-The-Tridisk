import Tridisk.ContactGeometry.LocalSpectralGap
import Tridisk.ContactGeometry.LocalJointDefect

/-! The joint arithmetic estimates applied to the actual Hilbert-space
coordinate vectors in the pinned corner. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem spectral_deficit_pooled (X Y : Fin 3 → H) {m : ℝ}
    (hm : 7/4 ≤ m) (hm' : 8/15 ≤ 2*m-3) (hm₃ : m ≤ 3)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hY : ∀ i, ‖Y i‖ ≤ 1) :
    let x := ∑ i, X i
    let y := ∑ i, Y i
    let Δ := 6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2)
    let E := ∑ i, ‖X i-Y i‖^2
    let d := 3*m-(m*(∑ i, (⟪X i,Y i⟫_ℂ).re)-(⟪x,y⟫_ℂ).re)
    0 ≤ d ∧
      Real.sqrt E+Real.sqrt Δ ≤ 3*Real.sqrt d ∧
      (2/3)*(4*Real.sqrt E+8*Real.sqrt Δ+2*Real.sqrt 3*‖x‖) ≤ 19*Real.sqrt d ∧
      Real.sqrt 3*min ‖x‖ ‖y‖ ≤ (411/100)*Real.sqrt d ∧
      (Δ+E)/2 ≤ 5*d ∧ (‖x‖*‖y‖+(Δ+E)/2)/2 ≤ 6*d := by
  let x := ∑ i, X i
  let y := ∑ i, Y i
  let Δ := 6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2)
  let E := ∑ i, ‖X i-Y i‖^2
  let P := ∑ i, ‖(X i-Y i)-((1/3 : ℝ) : ℂ) • (x-y)‖^2
  let Q := ‖x‖^2+‖y‖^2
  let d := 3*m-(m*(∑ i, (⟪X i,Y i⟫_ℂ).re)-(⟪x,y⟫_ℂ).re)
  have hΔ : 0 ≤ Δ := by
    have h (Z : Fin 3 → H) (hz : ∀ i, ‖Z i‖ ≤ 1) : ∑ i, ‖Z i‖^2 ≤ 3 := by
      calc
        _ ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
          simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hz i)
        _ = 3 := by simp
    dsimp [Δ]
    linarith only [h X hX,h Y hY]
  have hP : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hE₀ : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hE' := center_energy (fun i => X i-Y i)
  rw [sum_sub_distrib] at hE'
  change P = E-‖x-y‖^2/3 at hE'
  have hpair : ‖x-y‖^2 ≤ 2*Q := by
    dsimp [Q]
    linarith only [norm_add_sq (𝕜 := ℂ) x y, norm_sub_sq (𝕜 := ℂ) x y, sq_nonneg ‖x+y‖]
  have hE : E ≤ P+2*Q/3 := calc
    E = P+‖x-y‖^2/3 := by rw [hE']; ring
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_right hpair (by norm_num)) _
  have hd : (m/2)*(Δ+P)+((2*m-3)/6)*Q ≤ d := spectral_deficit X Y hm₃
  let u := (m/2)*Δ
  let v := d-u
  obtain ⟨hu,hv,hΔ',hE'',hQ'⟩ := local_joint_defect_budget hm hm' hΔ hP hQ hE hd
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  have heq : u+v = d := by dsimp [v]; ring
  have hd₀ : 0 ≤ d := heq ▸ add_nonneg hu hv
  have hh := local_joint_diagonal_linear_bounds hu hv hΔ hE₀ hQ hΔ' hE'' hQ'
  have hh' := local_joint_row_real_bounds hu hv (norm_nonneg x) (norm_nonneg y)
    (show ‖x‖^2+‖y‖^2 ≤ Q from le_rfl) hΔ' hE'' hQ'
  have hx : ‖x‖ ≤ Real.sqrt Q := by
    rw [← Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt
    dsimp [Q]
    linarith only [sq_nonneg ‖y‖]
  have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.sqrt 3 by positivity)
  rw [heq] at hh hh'
  exact ⟨hd₀,hh.1,by linarith only [hx',hh.2],hh'.1,hh'.2.1,hh'.2.2⟩

end Tridisk.ContactGeometry
