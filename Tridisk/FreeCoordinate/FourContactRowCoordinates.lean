import Tridisk.FreeCoordinate.FourContactCayley

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

def rowIndex (s : Fin 4) (j : Fin 5) : Fin 20 := ⟨5 * s.val + j.val, by omega⟩

@[simp] theorem contact_rowIndex (s : Fin 4) (j : Fin 5) :
    contactOfRow (rowIndex s j) = s := by
  ext
  change (5 * s.val + j.val) / 5 = s.val
  rw [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem kind_rowIndex (s : Fin 4) (j : Fin 5) :
    (rowIndex s j).val % 5 = j.val := by
  change (5 * s.val + j.val) % 5 = j.val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem mono_left (j : Fin 10) : monomialOfColumn (Fin.castAdd 10 j) = j := by
  ext
  exact Nat.mod_eq_of_lt j.isLt

@[simp] theorem mono_right (j : Fin 10) : monomialOfColumn (Fin.natAdd 10 j) = j := by
  ext
  change (10 * 1 + j.val) % 10 = j.val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem col_left (j : Fin 10) : (Fin.castAdd 10 j).val < 10 := j.isLt

@[simp] theorem col_right (j : Fin 10) : ¬(Fin.natAdd 10 j).val < 10 := by
  change ¬ 10 + j.val < 10
  exact Nat.not_lt_of_ge (Nat.le_add_right _ _)

noncomputable def complexCoefficient (c : Fin 20 → ℝ) (m : Fin 10) : ℂ :=
  ⟨c (Fin.castAdd 10 m), c (Fin.natAdd 10 m)⟩

noncomputable def evalQuadratic (c : Fin 20 → ℝ) (p : Fin 3 → ℂ) : ℂ :=
  ∑ m, complexCoefficient c m * pointMonomial p m

noncomputable def evalMonomialVariation (c : Fin 20 → ℝ) (p : Fin 3 → ℂ) (d : Fin 3) : ℂ :=
  ∑ m, (exponent m d : ℂ) * complexCoefficient c m * pointMonomial p m

noncomputable def rawValue (c : Fin 20 → ℝ) (s : Fin 4) : ℂ :=
  ∑ m, complexCoefficient c m * complexPair (monomialNumerator s m)

noncomputable def rawVariation (c : Fin 20 → ℝ) (s : Fin 4) (d : Fin 3) : ℂ :=
  ∑ m, (exponent m d : ℂ) * complexCoefficient c m * complexPair (monomialNumerator s m)

theorem rawValue_eval (c : Fin 20 → ℝ) (s : Fin 4) :
    rawValue c s = (monomialDenominator s : ℂ) * evalQuadratic c (pointValue s) := by
  simp only [rawValue, evalQuadratic, monomialNumerator_value, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rawVariation_eval (c : Fin 20 → ℝ) (s : Fin 4) (d : Fin 3) :
    rawVariation c s d = (monomialDenominator s : ℂ) *
      evalMonomialVariation c (pointValue s) d := by
  simp only [rawVariation, evalMonomialVariation, monomialNumerator_value, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def rowApplication (c : Fin 20 → ℝ) (i : Fin 20) : ℝ :=
  ∑ j, (exactJetEntry i j : ℝ) * c j


end Tridisk.FreeCoordinate.FourContact
