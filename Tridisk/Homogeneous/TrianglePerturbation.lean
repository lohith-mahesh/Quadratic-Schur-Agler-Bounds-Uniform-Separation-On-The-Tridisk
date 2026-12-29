import Tridisk.Homogeneous.TriangleCoordinates
import Tridisk.Homogeneous.TriangleTwoProbe
import Tridisk.Homogeneous.RealLeadingExpansion

/-! Connect the scalar two-probe test to one-coordinate perturbations in
the normalized weighted unitary coordinates. -/

namespace Tridisk

open scoped Matrix ENNReal
open ComplexConjugate
open Certificates.TriangleDerivativeChecks

def torusPerturb (z : Torus 3) (j : Fin 3) (δ : ℂ) (hδ : ‖1 + δ‖ = 1) : Torus 3 :=
  ⟨fun i => if i = j then (1 + δ) * z.val i else z.val i, fun i => by
    dsimp only
    split_ifs
    · rw [norm_mul, hδ, z.property i, one_mul]
    · exact z.property i⟩

private theorem weighted_perturb (W : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ)
    (z : Torus 3) (j : Fin 3) (δ : ℂ) (hδ : ‖1 + δ‖ = 1) (k : Fin 3) :
    weightedUnitaryCoordinates W d (torusPerturb z j δ hδ).val k =
      weightedUnitaryCoordinates W d z.val k + δ * weightedUnitaryColumn W d z.val j k := by
  let v : Fin 3 → ℂ := fun i => (Real.sqrt (d i) : ℂ) * z.val i
  have he : (fun i => (Real.sqrt (d i) : ℂ) * (torusPerturb z j δ hδ).val i) =
      v + δ • (Pi.single j (v j) : Fin 3 → ℂ) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [torusPerturb, if_true, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, v]
      ring
    · simp [torusPerturb, hi, Pi.single_eq_of_ne hi, v]
  unfold weightedUnitaryCoordinates weightedUnitaryColumn
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

/-- At the phase-aligned path point, the exact probe is a lower bound for
the scalar norm. The common phase relates the third coordinate and its
distinguished column with opposite signs. -/
theorem triangle_probe_of_aligned_torus (p : Polynomial 3)
    (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∑ i, d i = 1) (z : Torus 3) (j : Fin 3)
    (x y h a t S : ℝ) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hY0 : weightedUnitaryCoordinates W d z.val 0 = (x : ℂ))
    (hY1 : weightedUnitaryCoordinates W d z.val 1 = (y : ℂ))
    (hY2 : weightedUnitaryCoordinates W d z.val 2 = -(h : ℂ) * φ)
    (hC2 : weightedUnitaryColumn W d z.val j 2 = (a : ℂ) * φ)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2)
    (hS : ∀ v : Torus 3, ‖MvPolynomial.eval v.val p‖ ≤ S) :
    probeF h a (d j) ≤ S := by
  let C := weightedUnitaryColumn W d z.val j
  have hxy : x^2 + y^2 = 1 - h^2 := by
    have H := weightedUnitaryCoordinates_energy W hW d hd z
    rw [Fin.sum_univ_three, hD, hY0, hY1, hY2, norm_mul, norm_neg, hφ, mul_one] at H
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs, eq_sub_iff_add_eq] using H
  have hCenergy : ‖C 0‖^2 + ‖C 1‖^2 = d j - a^2 := by
    have H := weightedUnitaryColumn_energy W hW d hd z j
    rw [Fin.sum_univ_three, hC2, norm_mul, hφ, mul_one] at H
    simpa [C, Complex.norm_real, Real.norm_eq_abs, sq_abs, eq_sub_iff_add_eq] using H
  have hCpair : (x : ℂ) * C 0 + (y : ℂ) * C 1 = ((d j + a*h : ℝ) : ℂ) := by
    have H := weightedUnitaryColumn_pair W hW d hd z j
    change dotProduct (star (weightedUnitaryCoordinates W d z.val)) C = _ at H
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, hY0, hY1, hY2, Complex.star_def,
      map_mul, map_neg, Complex.conj_ofReal] at H
    have hC2' : C 2 = (a : ℂ) * φ := hC2
    have hφ' : φ * conj φ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hφ]; norm_num
    have he : -(h : ℂ) * conj φ * C 2 = -((a*h : ℝ) : ℂ) := by
      rw [hC2', Complex.ofReal_mul]
      calc
        _ = -((a : ℂ) * (h : ℂ)) * (φ * conj φ) := by ring
        _ = _ := by rw [hφ', mul_one]
    rw [he] at H
    push_cast at H ⊢
    linear_combination H
  have hR : 0 < 1 - h^2 := by nlinarith [hh.1, hh.2]
  obtain ⟨ξ, hξ, hExp⟩ := exists_realLeading_expansion x y (1-h^2) (d j + a*h)
    (d j-a^2) (C 0) (C 1) hR hxy hCpair hCenergy
  let b : ℂ := (t : ℂ) * φ ^ 2
  have hEval (δ : ℂ) (hδ : ‖1 + δ‖ = 1) :
      ‖((1 - h^2 : ℝ) : ℂ) * (1 + (((d j + a*h)/(1-h^2) : ℝ) : ℂ) * δ)^2
        + ξ^2 * δ^2 + b * (-(h : ℂ) + (a : ℂ)*δ)^2‖ ≤ S := by
    have H := hS (torusPerturb z j δ hδ)
    have E := hq (torusPerturb z j δ hδ)
    dsimp only at E
    rw [weighted_perturb, weighted_perturb, weighted_perturb, hY0, hY1, hY2, hC2] at E
    have he0 : weightedUnitaryColumn W d z.val j 0 = C 0 := rfl
    have he1 : weightedUnitaryColumn W d z.val j 1 = C 1 := rfl
    rw [he0, he1, hExp δ] at E
    rw [E] at H
    convert H using 2 <;> dsimp only [b] <;> ring
  apply triangle_twoProbe_lower hh.1 hh.2 ha.le ξ b hξ
  intro δ hδ
  rcases Set.mem_insert_iff.mp hδ with rfl | hs
  · exact hEval _ triangle_probePhase_norm
  · have hs' := Set.mem_singleton_iff.mp hs
    subst δ
    apply hEval
    rw [show 1 + conj probeDelta = conj (1 + probeDelta) by simp, Complex.norm_conj]
    exact triangle_probePhase_norm

end Tridisk
