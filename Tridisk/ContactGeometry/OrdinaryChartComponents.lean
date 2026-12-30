import Tridisk.ContactGeometry.OrdinaryCoefficientChart
import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Mathlib.Topology.Instances.Matrix

/-! # Continuous recovery of the constant, linear and symmetric matrix data -/

namespace Tridisk.ContactGeometry

open FiniteMoments MvPolynomial
open scoped BigOperators Matrix

def ordinaryLinearIndex (i : Fin 3) : OrdinaryCoefficient :=
  ⟨coordinate i, by simp⟩

def ordinaryQuadraticIndex (i j : Fin 3) : OrdinaryCoefficient :=
  ⟨coordinate i + coordinate j, by simp⟩

theorem ordinaryQuadraticIndex_comm (i j : Fin 3) :
    ordinaryQuadraticIndex i j = ordinaryQuadraticIndex j i :=
  Subtype.ext (add_comm ..)

@[simp] theorem asFinsupp_ordinaryLinearIndex (i : Fin 3) :
    asFinsupp (ordinaryLinearIndex i).val = Finsupp.single i 1 := by
  classical
  apply Finsupp.ext
  intro j
  simp [ordinaryLinearIndex, coordinate, Finsupp.single_apply, eq_comm]

@[simp] theorem asFinsupp_ordinaryQuadraticIndex (i j : Fin 3) :
    asFinsupp (ordinaryQuadraticIndex i j).val =
      Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  apply Finsupp.ext
  intro k
  simp [ordinaryQuadraticIndex, coordinate, Finsupp.single_apply, eq_comm]

@[simp] theorem asFinsupp_ordinaryConstantIndex :
    asFinsupp (constantIndex 3 2).val = 0 := by
  apply Finsupp.ext
  intro j
  simp [constantIndex]

def ordinaryConstantCoeff (x : OrdinaryChart) : ℂ := x (constantIndex 3 2)

def ordinaryLinearCoeffs (x : OrdinaryChart) : Fin 3 → ℂ := fun i => x (ordinaryLinearIndex i)

noncomputable def ordinaryQuadraticMatrix (x : OrdinaryChart) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = j then x (ordinaryQuadraticIndex i j) else x (ordinaryQuadraticIndex i j)/2

theorem continuous_ordinaryConstantCoeff : Continuous ordinaryConstantCoeff := continuous_apply _

theorem continuous_ordinaryLinearCoeffs : Continuous ordinaryLinearCoeffs :=
  continuous_pi fun i => continuous_apply (ordinaryLinearIndex i)

theorem continuous_ordinaryQuadraticMatrix : Continuous ordinaryQuadraticMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc : Continuous (fun x : OrdinaryChart => x (ordinaryQuadraticIndex i j)) :=
    continuous_apply _
  by_cases h : i = j
  · simpa only [ordinaryQuadraticMatrix, if_pos h] using hc
  · simpa only [ordinaryQuadraticMatrix, if_neg h] using hc.div_const (2 : ℂ)

theorem ordinaryQuadraticMatrix_isSymm (x : OrdinaryChart) : (ordinaryQuadraticMatrix x).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [Matrix.transpose_apply, ordinaryQuadraticMatrix, h, Ne.symm h,
      ordinaryQuadraticIndex_comm i j]

private theorem homogeneousLinearComponent (l : Fin 3 → ℂ) :
    (linearComponent l).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun i _ => isHomogeneous_C_mul_X _ _

private theorem homogeneousQuadraticMatrix (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (quadraticPolynomial A).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  exact fun j _ => ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)).C_mul _

private noncomputable abbrev unitExponent (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1

private theorem unitExponent_inj : Function.Injective unitExponent :=
  Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)

private theorem sum_unitExponent_eq (i j k l : Fin 3) :
    unitExponent k + unitExponent l = unitExponent i + unitExponent j ↔
      (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  constructor
  · intro h
    by_cases hki : k = i
    · subst k
      exact Or.inl ⟨rfl, unitExponent_inj (add_left_cancel h)⟩
    · have hkj : k = j := by
        by_contra hkj
        have he := DFunLike.congr_fun h k
        simp [unitExponent, Finsupp.single_apply, hki, hkj, Ne.symm hki, Ne.symm hkj] at he
      subst j
      rw [add_comm (unitExponent i) (unitExponent k)] at h
      exact Or.inr ⟨rfl,unitExponent_inj (add_left_cancel h)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact add_comm ..

private theorem coeff_const_linear_quadratic_zero (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (C c + linearComponent l + quadraticPolynomial A).coeff 0 = c := by
  rw [coeff_add, coeff_add, coeff_zero_C,
    (homogeneousLinearComponent l).coeff_eq_zero (by simp),
    (homogeneousQuadraticMatrix A).coeff_eq_zero (by simp)]
  simp

private theorem coeff_const_linear_quadratic_linear (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    (C c + linearComponent l + quadraticPolynomial A).coeff (unitExponent i) = l i := by
  classical
  rw [coeff_add, coeff_add,
    (isHomogeneous_C (Fin 3) c).coeff_eq_zero (by simp [unitExponent]),
    (homogeneousQuadraticMatrix A).coeff_eq_zero (by simp [unitExponent])]
  simp only [zero_add, add_zero, linearComponent, X, C_mul_monomial, mul_one, coeff_sum,
    coeff_monomial, unitExponent_inj.eq_iff]
  simp

private theorem coeff_const_linear_quadratic_quadratic (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (C c + linearComponent l + quadraticPolynomial A).coeff
      (unitExponent i + unitExponent j) = A i j + if i = j then 0 else A j i := by
  classical
  rw [coeff_add, coeff_add,
    (isHomogeneous_C (Fin 3) c).coeff_eq_zero (by simp [unitExponent, Finsupp.degree_add]),
    (homogeneousLinearComponent l).coeff_eq_zero (by simp [unitExponent, Finsupp.degree_add])]
  simp only [zero_add, quadraticPolynomial, X, C_mul_monomial, mul_one, monomial_mul,
    coeff_sum, coeff_monomial, sum_unitExponent_eq]
  have h (k l : Fin 3) :
      (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then A k l else 0) =
        (if k = i then if l = j then A k l else 0 else 0) +
        (if i = j then 0 else if k = j then if l = i then A k l else 0 else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hki : k = i <;> by_cases hli : l = i <;> simp [hki,hli]
    · by_cases hki : k = i
      · have hkj : k ≠ j := fun hk => hij (hki.symm.trans hk)
        by_cases hlj : l = j <;> simp [hij,hki,hkj,hlj]
      · by_cases hkj : k = j <;> by_cases hli : l = i <;> simp [hij, Ne.symm hij,hki,hkj,hli]
  have hs (a b : Fin 3) :
      (∑ k, ∑ l, if k = a then (if l = b then A k l else 0) else 0) = A a b := by
    calc
      _ = ∑ k, if k = a then A k b else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = a <;> simp [hk]
      _ = _ := by simp
  simp_rw [h, Finset.sum_add_distrib]
  by_cases hij : i = j <;> simp only [hij, if_true, if_false, hs, Finset.sum_const_zero, add_zero]

theorem ordinaryComponents_eq_of_chartPoly_eq (x : OrdinaryChart) (c : ℂ)
    (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (h : chartPoly x = C c + linearComponent l + quadraticPolynomial A) :
    ordinaryConstantCoeff x = c ∧ ordinaryLinearCoeffs x = l ∧ ordinaryQuadraticMatrix x = A := by
  have hc : ordinaryConstantCoeff x = c := by
    rw [ordinaryConstantCoeff, ← coeff_chartPoly x (constantIndex 3 2), h,
      asFinsupp_ordinaryConstantIndex, coeff_const_linear_quadratic_zero]
  have hl : ordinaryLinearCoeffs x = l := by
    funext i
    rw [ordinaryLinearCoeffs, ← coeff_chartPoly x (ordinaryLinearIndex i), h,
      asFinsupp_ordinaryLinearIndex, coeff_const_linear_quadratic_linear]
  have hq : ordinaryQuadraticMatrix x = A := by
    ext i j
    have he := coeff_chartPoly x (ordinaryQuadraticIndex i j)
    rw [h, asFinsupp_ordinaryQuadraticIndex, coeff_const_linear_quadratic_quadratic] at he
    have hsym : A j i = A i j := congr_fun₂ hA i j
    by_cases hij : i = j
    · simp [ordinaryQuadraticMatrix, hij] at he ⊢
      exact he.symm
    · simp only [ordinaryQuadraticMatrix, hij, if_false]
      rw [← he, if_neg hij, hsym]
      ring
  exact ⟨hc, hl, hq⟩

theorem chartPoly_components (x : OrdinaryChart) :
    chartPoly x = C (ordinaryConstantCoeff x) + linearComponent (ordinaryLinearCoeffs x) +
      quadraticPolynomial (ordinaryQuadraticMatrix x) := by
  obtain ⟨c,l,A,hA,h⟩ := exists_quadratic_degree_components (chartPoly x) (chartPoly_degree x)
  obtain ⟨hc, hl, hq⟩ := ordinaryComponents_eq_of_chartPoly_eq x c l A hA h
  rw [hc,hl,hq,h]

theorem homogeneousComponent_one_chartPoly (x : OrdinaryChart) :
    homogeneousComponent 1 (chartPoly x) = linearComponent (ordinaryLinearCoeffs x) := by
  rw [chartPoly_components]
  have h₀ := homogeneousComponent_of_mem (m := 1)
    (isHomogeneous_C  (Fin 3) (ordinaryConstantCoeff x))
  have h₁ := homogeneousLinearComponent (ordinaryLinearCoeffs x)
  have h₂ := homogeneousQuadraticMatrix (ordinaryQuadraticMatrix x)
  simp only [map_add, h₀, if_neg (by decide : (1 : ℕ) ≠ 0),
    homogeneousComponent_of_mem (m := 1) h₁, if_pos rfl,
    homogeneousComponent_of_mem (m := 1) h₂, if_neg (by decide : (1 : ℕ) ≠ 2),
    if_true, zero_add, add_zero]

/-- Coefficients of an actual degree-two polynomial are recovered canonically
and vary continuously in the finite monomial chart. -/
theorem polynomial_components_from_chart (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    let x := polynomialVector 2 p
    p = C (ordinaryConstantCoeff x) + linearComponent (ordinaryLinearCoeffs x) +
      quadraticPolynomial (ordinaryQuadraticMatrix x) := by
  simpa only [chartPoly_chart p hp] using chartPoly_components (polynomialVector 2 p)

end Tridisk.ContactGeometry
