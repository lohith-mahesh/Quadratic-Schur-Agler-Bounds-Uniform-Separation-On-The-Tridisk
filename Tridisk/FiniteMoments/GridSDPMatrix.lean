import Tridisk.FiniteMoments.GridSDPTransfer
import Tridisk.FiniteMoments.GridRealification

/-! # Matrix inequalities and rational cyclic data for the grid SDP -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ComplexOrder

variable {m : ℕ} [NeZero m]

/-- The spectral coordinate matrix in the diagonal basis. -/
noncomputable def spectralDiagonal (r : ℝ) (i : Fin 3) : Matrix (Box m) (Box m) ℂ :=
  Matrix.diagonal (fun χ => gridEigenvalue r (χ i))

omit [NeZero m] in
@[simp] theorem spectralDiagonal_mulVec (r : ℝ) (i : Fin 3) (x : Box m → ℂ) :
    spectralDiagonal r i *ᵥ x = diagonalOperator r i x := by
  funext χ
  rw [spectralDiagonal, Matrix.mulVec_diagonal]
  rfl

private theorem energy_defect {ι : Type*} [Fintype ι]
    (G S : Matrix ι ι ℂ) (x : ι → ℂ) :
    energy (G - Sᴴ * G * S) x = energy G x - energy G (S *ᵥ x) := by
  have he : star x ⬝ᵥ (Sᴴ * G * S) *ᵥ x =
      star (S *ᵥ x) ⬝ᵥ G *ᵥ (S *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  simp [energy, form, Matrix.sub_mulVec, dotProduct_sub, he]

private theorem energy_real {ι : Type*} [Fintype ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (x : ι → ℂ) : (form G x x).im = 0 := by
  have he : star (form G x x) = form G x x := by
    simp only [form, ← star_dotProduct_star, Matrix.star_mulVec, hG.eq,
      ← Matrix.dotProduct_mulVec, star_star]
  have h := congrArg Complex.im he
  simp [Complex.star_def] at h
  linarith

theorem matrix_defect_iff {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (S : Matrix ι ι ℂ) :
    (G - Sᴴ * G * S).PosSemidef ↔ ∀ x, energy G (S *ᵥ x) ≤ energy G x := by
  constructor
  · intro h x
    have he : 0 ≤ energy (G - Sᴴ * G * S) x := h.re_dotProduct_nonneg x
    rw [energy_defect G S x] at he
    exact sub_nonneg.mp he
  · intro h
    have hh := hG.sub (Matrix.isHermitian_conjTranspose_mul_mul S hG)
    refine ⟨hh, fun x => ?_⟩
    change 0 ≤ form (G - Sᴴ * G * S) x x
    rw [Complex.nonneg_iff]
    exact ⟨by change 0 ≤ energy (G - Sᴴ * G * S) x; rw [energy_defect]; exact sub_nonneg.mpr (h x),
      (energy_real hh x).symm⟩

omit [NeZero m] in
theorem gridFeasible_iff_SDP (r : ℝ) (G : Matrix (Box m) (Box m) ℂ) :
    GridFeasible r G ↔ G.PosSemidef ∧ ((1 : Box m → ℂ) ⬝ᵥ G *ᵥ 1 = 1) ∧
      ∀ i, (G - (spectralDiagonal r i)ᴴ * G * spectralDiagonal r i).PosSemidef := by
  constructor
  · intro h
    refine ⟨h.psd, ?_, fun i => (matrix_defect_iff h.psd.isHermitian _).mpr
      (by simpa only [spectralDiagonal_mulVec] using h.contractive i)⟩
    have hr := h.unit
    have hi := energy_real h.psd.isHermitian (1 : Box m → ℂ)
    change (form G 1 1).re = 1 at hr
    have he : form G 1 1 = 1 := Complex.ext (by simpa using hr) (by simpa using hi)
    simpa [form] using he
  · rintro ⟨hp, hu, hc⟩
    refine ⟨hp, ?_, fun i x => ?_⟩
    · simpa [energy, form] using congrArg Complex.re hu
    · simpa only [spectralDiagonal_mulVec] using (matrix_defect_iff hp.isHermitian
        (spectralDiagonal r i)).mp (hc i) x

/-- The cyclic matrix entries are zero, one or the rational wrap weight.
No roots of unity enter the wrapped SDP coefficients. -/
def rationalWrapMatrix (w : ℚ) (i : Fin 3) : Matrix (Box m) (Box m) ℚ :=
  fun b a => if previous i b = a then (if b i = 0 then w else 1) else 0

theorem rationalWrapMatrix_is_wrap (w : ℚ) (i : Fin 3) :
    (rationalWrapMatrix (m := m) w i).map (fun q => (q : ℂ)) =
      LinearMap.toMatrix' (wrap (m := m) (w : ℂ) i) := by
  classical
  ext b a
  rw [LinearMap.toMatrix'_apply]
  change (↑((if previous i b = a then (if b i = 0 then w else 1) else 0) : ℚ) : ℂ) =
    (if b i = 0 then (w : ℂ) else 1) * (if previous i b = a then (1 : ℂ) else 0)
  by_cases h : previous i b = a
  · subst a
    by_cases hb : b i = 0 <;> simp [hb]
  · simp [h]

end Tridisk.FiniteMoments.Grid
