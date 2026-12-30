import Tridisk.ContactGeometry.DominantDiskCoefficient
import Tridisk.ContactGeometry.PinnedMonomialMoments
import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.FiniteMoments.PinnedCorners
import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.Foundations.Constants

/-! The dominant constant face is uniformly below the equilateral ratio. -/

namespace Tridisk.ContactGeometry

open ENNReal MvPolynomial Matrix Complex Tridisk.FiniteMoments
open scoped ENNReal ComplexConjugate

theorem quadraticComponent_homogeneous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (quadraticPolynomial A).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (σ := Fin d) (A i j)).mul
    ((MvPolynomial.isHomogeneous_X (R := ℂ) i).mul (MvPolynomial.isHomogeneous_X (R := ℂ) j))

theorem dominantConstant_of_homogeneous_bound (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hcmp : schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A))
    (h : polydiskNorm (C c + linearComponent l + quadraticPolynomial A) ≤ 1)
    (hc : 109853 / 128000 ≤ ‖c‖) :
    pinnedNorm 2 (C c + linearComponent l + quadraticPolynomial A) < ENNReal.ofReal gamma := by
  let p := C c + linearComponent l + quadraticPolynomial A
  let q := quadraticPolynomial A
  let b : ℝ := ∑ i, ‖l i‖
  let z : Torus 3 := ⟨fun i => aligningPhase (l i), fun i => aligningPhase_unit _⟩
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hlin : eval z.val (linearComponent l) = (b : ℂ) := by simp [b, z, eval_linearComponent]
  have hc1 : ‖c‖ ≤ 1 := by linarith [evenPart_pointwise c l A h z, norm_nonneg (eval z.val q)]
  have hb : b ≤ (23 / 100) * ‖c‖ := by
    let r := aligningPhase c
    let s := conj r
    have hr : ‖r‖ = 1 := aligningPhase_unit _
    have hs : ‖s‖ = 1 := by simp [s, hr]
    have hrs : r * s = 1 := by
      rw [show s = conj r by rfl, Complex.mul_conj, ← Complex.sq_norm, hr]
      norm_num
    let d := r * s ^ 2 * eval z.val q
    apply dominantDiskFirstCoefficient_le ‖c‖ b hc hc1 d
    intro t ht
    have hts : ‖t*s‖ = 1 := by simp [norm_mul, ht, hs]
    have HH := radial_bound_one h z (t*s) hts
    change ‖c + t*s * eval z.val (linearComponent l) + (t*s)^2 * eval z.val q‖ ≤ 1 at HH
    have he : (‖c‖ : ℂ) + (b : ℂ) * t + d*t^2 =
        r * (c + t*s * eval z.val (linearComponent l) + (t*s)^2 * eval z.val q) := by
      rw [hlin, ← mul_aligningPhase c]
      dsimp only [d,r]
      change aligningPhase c * s = 1 at hrs
      linear_combination -(b : ℂ) * t * hrs
    rw [he, norm_mul, hr, one_mul]
    exact HH
  have hq : polydiskNorm q ≤ ENNReal.ofReal (1 - ‖c‖) := by
    rw [polydiskNorm_eq_torusNorm]
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    linarith [evenPart_pointwise c l A h x]
  have hqH := quadraticComponent_homogeneous A
  have hqM : pinnedNorm 2 q ≤ ENNReal.ofReal (gamma * (1 - ‖c‖)) := by
    rw [pinnedNorm_two_eq_schurAglerNorm_of_homogeneous _ hqH, ENNReal.ofReal_mul gamma_pos.le]
    exact hcmp.trans (mul_le_mul_left' hq _)
  obtain ⟨G, hG, he⟩ := pinnedNorm_attains 2 p
  have hqG : ‖pinnedMomentVector hG q‖ ≤ gamma * (1 - ‖c‖) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg gamma_pos.le (sub_nonneg.mpr hc1))).mp
      ((pinnedMoment_le_pinnedNorm hG q).trans hqM)
  have hl : ‖pinnedMomentVector hG (linearComponent l)‖ ≤ b := by
    change ‖polynomialMomentLinear hG.posSemidef (linearComponent l)‖ ≤ b
    have hlin' : linearComponent l = ∑ i, l i • X i := by
      simp [linearComponent, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hlin', map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [map_smul, norm_smul, pinnedMoment_X hG i (by decide)]
    exact (mul_le_mul_of_nonneg_left (pinnedBasis_norm_le_one hG _) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hpc : ‖pinnedMomentVector hG (C c)‖ = ‖c‖ := by
    rw [pinnedMomentVector_C, norm_smul, pinnedUnit_norm, mul_one]
  have hP : ‖pinnedMomentVector hG p‖ < gamma := by
    change ‖polynomialMomentLinear hG.posSemidef (C c + linearComponent l + q)‖ < _
    simp only [map_add]
    apply (norm_add_le _ _).trans_lt
    apply (add_le_add_right (norm_add_le _ _) _).trans_lt
    change ‖pinnedMomentVector hG (C c)‖ + ‖pinnedMomentVector hG (linearComponent l)‖ +
      ‖pinnedMomentVector hG q‖ < _
    rw [hpc]
    have hg : 123 / 100 < gamma := by linarith only [gamma_bounds.1]
    have hprod : (123 / 100 : ℝ) * ‖c‖ < gamma * ‖c‖ :=
      mul_lt_mul_of_pos_right hg (by linarith only [hc])
    linarith
  change pinnedNorm 2 p < _
  rw [he]
  exact (ENNReal.ofReal_lt_ofReal_iff gamma_pos).mpr hP

end Tridisk.ContactGeometry
