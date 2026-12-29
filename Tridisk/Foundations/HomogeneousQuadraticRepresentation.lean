import Tridisk.Foundations.QuadraticPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Every homogeneous degree-two polynomial admits a symmetric complex
coefficient matrix in the conventions of this development. -/

namespace Tridisk

open scoped Matrix

private theorem degree_two_exponents {d : ℕ} (m : Fin d →₀ ℕ)
    (hm : m.sum (fun _ k => k) = 2) :
    ∃ i j : Fin d, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have h : (Finsupp.toMultiset m).card = 2 := by
    rw [Finsupp.card_toMultiset]
    exact hm
  obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp h
  refine ⟨i,j,?_⟩
  apply Multiset.toFinsupp.symm.injective
  change Finsupp.toMultiset m = Finsupp.toMultiset _
  rw [Finsupp.toMultiset_add,hij]
  simp

private def matrixUnit {d : ℕ} (i j : Fin d) (c : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun k l => if k = i ∧ l = j then c else 0

private theorem quadraticPolynomial_matrixUnit {d : ℕ} (i j : Fin d) (c : ℂ) :
    quadraticPolynomial (matrixUnit i j c) =
      MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j) := by
  unfold quadraticPolynomial
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [matrixUnit]
    · intro x _ hx; simp [matrixUnit,hx]
    · simp
  · intro x _ hx; simp [matrixUnit,hx]
  · simp

private theorem quadraticPolynomial_matrix_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    quadraticPolynomial (A+B) = quadraticPolynomial A + quadraticPolynomial B := by
  simp only [quadraticPolynomial, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem quadraticPolynomial_matrix_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    quadraticPolynomial (∑ i ∈ s, A i) = ∑ i ∈ s, quadraticPolynomial (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadraticPolynomial]
  | insert i _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, quadraticPolynomial_matrix_add, ih]

/-- Surjectivity of the symmetric coefficient convention onto homogeneous
degree-two complex polynomials in any finite number of variables. -/
theorem exists_symmetric_quadraticPolynomial {d : ℕ} (p : Polynomial d)
    (hp : p.IsHomogeneous 2) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ, A.IsSymm ∧ quadraticPolynomial A = p := by
  classical
  let I := {m // m ∈ p.support}
  have h (m : I) : ∃ i j : Fin d, m.val = Finsupp.single i 1 + Finsupp.single j 1 := by
    have h := hp (MvPolynomial.mem_support_iff.mp m.property)
    rw [Finsupp.weight_apply] at h
    exact degree_two_exponents m.val (by simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h)
  choose i j hij using h
  let A (m : I) := matrixUnit (i m) (j m) (p.coeff m.val/2) +
    matrixUnit (j m) (i m) (p.coeff m.val/2)
  refine ⟨∑ m : I, A m, ?_, ?_⟩
  · ext k l
    simp only [Matrix.transpose_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp only [A, Matrix.add_apply, matrixUnit, and_comm]
    ac_rfl
  · rw [quadraticPolynomial_matrix_sum]
    have he (m : I) : quadraticPolynomial (A m) = MvPolynomial.monomial m.val (p.coeff m.val) := by
      dsimp only [A]
      rw [quadraticPolynomial_matrix_add, quadraticPolynomial_matrixUnit, quadraticPolynomial_matrixUnit,
        mul_comm (MvPolynomial.X (j m)), ← add_mul, ← map_add]
      have hcoeff : p.coeff m.val / 2 + p.coeff m.val / 2 = p.coeff m.val := by ring
      rw [hcoeff, hij m]
      simp [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    simp only [he]
    change (∑ m ∈ p.support.attach, MvPolynomial.monomial m.val (p.coeff m.val)) = p
    exact (Finset.sum_attach p.support (fun m => MvPolynomial.monomial m (p.coeff m))).trans p.as_sum.symm

end Tridisk
