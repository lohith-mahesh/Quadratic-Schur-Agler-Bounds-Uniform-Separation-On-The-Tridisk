import Tridisk.FreeCoordinate.FourContactUnitContacts
import Tridisk.FreeCoordinate.FourContactTangentRows
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

noncomputable def angularJet (c : Fin 20 → ℝ) (s : Fin 4) (d : Fin 3) : ℝ :=
  -(conj (phaseValue s) * evalMonomialVariation c (pointValue s) d).im

theorem tangent_row_scaled (c : Fin 20 → ℝ) (s : Fin 4) (d : Fin 3) :
    rowApplication c (rowIndex s (directionOfRow d)) =
      (phaseDenominator s : ℝ) * (monomialDenominator s : ℝ) * angularJet c s d := by
  have hP : (phaseDenominator s : ℂ) ≠ 0 := by exact_mod_cast (phaseDenominator_pos s).ne'
  have hphase : (phaseDenominator s : ℂ) * phaseValue s =
      complexPair (phaseNumerator s) := mul_div_cancel₀ _ hP
  rw [tangent_row, rawVariation_eval, ← hphase, map_mul, map_intCast]
  rw [show (phaseDenominator s : ℂ) * conj (phaseValue s) *
      ((monomialDenominator s : ℂ) * evalMonomialVariation c (pointValue s) d) =
    ((phaseDenominator s : ℂ) * (monomialDenominator s : ℂ)) *
      (conj (phaseValue s) * evalMonomialVariation c (pointValue s) d) by ring]
  simp [angularJet, mul_im, mul_re] <;> ring

theorem exact_angular_stationarity_of_jet (hJet : ExactJetEquations) (s : Fin 4) (d : Fin 3) : angularJet exactCoefficient s d = 0 := by
  have h := normalizedJetEquation_of_jet hJet (rowIndex s (directionOfRow d))
  rw [tangent_row_scaled] at h
  have he : exactJetTarget (rowIndex s (directionOfRow d)) = 0 := by
    simp [exactJetTarget, contact_rowIndex, kind_rowIndex, directionOfRow]
  rw [he, Int.cast_zero, mul_eq_zero] at h
  have hp : (phaseDenominator s : ℝ) ≠ 0 := by exact_mod_cast (phaseDenominator_pos s).ne'
  have hm : (monomialDenominator s : ℝ) ≠ 0 := by exact_mod_cast (monomialDenominator_pos s).ne'
  exact h.resolve_left (mul_ne_zero hp hm)

theorem rowIndex_surjective : Function.Surjective
    (fun z : Fin 4 × Fin 5 => rowIndex z.1 z.2) := by
  intro j
  refine ⟨⟨contactOfRow j, ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩⟩, ?_⟩
  ext
  change 5 * (j.val / 5) + j.val % 5 = j.val
  omega

theorem jets_injective_of_matrix
    (hMat : Function.Injective (exactJetMatrix.map (Int.castRingHom ℝ)).mulVec) : Function.Injective (fun c : Fin 20 → ℝ =>
    (fun s => evalQuadratic c (pointValue s), fun s d => angularJet c s d)) := by
  intro a b hab
  let M : Matrix (Fin 20) (Fin 20) ℝ := exactJetMatrix.map (Int.castRingHom ℝ)
  have hM : Function.Injective M.mulVec := hMat
  apply hM
  funext i
  obtain ⟨⟨s,j⟩, rfl⟩ := rowIndex_surjective i
  change rowApplication a (rowIndex s j) = rowApplication b (rowIndex s j)
  have hV : evalQuadratic a (pointValue s) = evalQuadratic b (pointValue s) :=
    congrFun (congrArg Prod.fst hab) s
  have hJ (d : Fin 3) : angularJet a s d = angularJet b s d :=
    congrFun (congrFun (congrArg Prod.snd hab) s) d
  fin_cases j
  · change rowApplication a (rowIndex s 0) = rowApplication b (rowIndex s 0)
    simp only [value_row_re, rawValue_eval, hV]
  · change rowApplication a (rowIndex s 1) = rowApplication b (rowIndex s 1)
    simp only [value_row_im, rawValue_eval, hV]
  · change rowApplication a (rowIndex s (directionOfRow 0)) = rowApplication b (rowIndex s (directionOfRow 0))
    simp only [tangent_row_scaled, hJ]
  · change rowApplication a (rowIndex s (directionOfRow 1)) = rowApplication b (rowIndex s (directionOfRow 1))
    simp only [tangent_row_scaled, hJ]
  · change rowApplication a (rowIndex s (directionOfRow 2)) = rowApplication b (rowIndex s (directionOfRow 2))
    simp only [tangent_row_scaled, hJ]


end Tridisk.FreeCoordinate.FourContact
