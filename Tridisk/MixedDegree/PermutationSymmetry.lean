import Tridisk.MixedDegree.SymmetricOperator
import Tridisk.MixedDegree.SymmetricScalar

/-! The sharp permutation-symmetric mixed-degree bound. -/

namespace Tridisk

open scoped ENNReal

private theorem symmetricMixed_deviations (a b ℓ : ℂ) :
    let x : Polynomial 3 := MvPolynomial.X 0
    let y : Polynomial 3 := MvPolynomial.X 1
    let z : Polynomial 3 := MvPolynomial.X 2
    let s := meanThree x y z
    symmetricMixedPolynomial a b ℓ =
      (a - b) • ((x - s) * (x - s) + (y - s) * (y - s) + (z - s) * (z - s)) +
      (3 * (a + 2 * b)) • (s * s) + (3 * ℓ) • s := by
  simp only [symmetricMixedPolynomial, meanThree, quadraticPolynomial, Fin.sum_univ_three,
    Algebra.smul_def, ← MvPolynomial.algebraMap_eq, map_sub, map_add, map_mul,
    symmetricCoefficients, if_pos rfl,
    if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (0 : Fin 3) ≠ 2),
    if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
    if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1)]
  let M : Polynomial 3 := algebraMap ℂ (Polynomial 3) (1/3)
  let A : Polynomial 3 := algebraMap ℂ (Polynomial 3) a
  let B : Polynomial 3 := algebraMap ℂ (Polynomial 3) b
  let L : Polynomial 3 := algebraMap ℂ (Polynomial 3) ℓ
  let S : Polynomial 3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have h3 : (3 : Polynomial 3) * M = 1 := by
    dsimp only [M]
    rw [← map_ofNat (algebraMap ℂ (Polynomial 3)) 3, ← map_mul]
    norm_num
  simp only [map_ofNat, if_true]
  linear_combination (-(2*A+B)*M*S^2 - B*S^2 - L*S) * h3

theorem symmetricMixed_schurAgler_upper (a b ℓ : ℂ) :
    schurAglerNorm (symmetricMixedPolynomial a b ℓ) ≤
      ENNReal.ofReal gamma * polydiskNorm (symmetricMixedPolynomial a b ℓ) := by
  rw [← ofReal_scalarNormReal, ← ENNReal.ofReal_mul gamma_pos.le]
  apply sSup_le
  rintro _ ⟨E, g, h, hc, T, rfl⟩
  letI := g
  letI := h
  letI := hc
  apply ENNReal.ofReal_le_ofReal
  rw [← evaluationHom_eq_evaluate]
  conv_lhs => rw [symmetricMixed_deviations]
  simp only [map_add, map_mul, map_sub, map_smul, meanThree, evaluationHom_X]
  exact mean_deviation_operator_bound (T.operator 0) (T.operator 1) (T.operator 2)
    (T.contractive 0) (T.contractive 1) (T.contractive 2) (a-b) (a+2*b) ℓ _
    (mul_nonneg gamma_pos.le ENNReal.toReal_nonneg) (symmetricMixed_scalar_envelope a b ℓ)

end Tridisk
