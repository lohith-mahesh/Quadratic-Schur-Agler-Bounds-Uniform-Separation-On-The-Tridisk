import Tridisk.ContactGeometry.QuadraticCoefficientSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! The output phase and the three coordinate phases are independent when
the three square and at least one lower-degree coefficient are nonzero. -/

namespace Tridisk.ContactGeometry

open Set Module Complex

/-- Multiplication by the common output phase (i). -/
noncomputable def outputPhase (p : TridiskQuadraticCoefficients) : TridiskQuadraticCoefficients :=
  fun i => I*p i

/-- Infinitesimal rotation of coordinate (j) in the ordinary monomial
coefficient chart. -/
noncomputable def coordinatePhaseTangent (p : TridiskQuadraticCoefficients) (j : Fin 3) :
    TridiskQuadraticCoefficients :=
  fun i => I*(quadraticExponent i j:ℂ)*p i

/-- Index of the unmixed square of one variable. -/
def squareCoefficientSlot (j : Fin 3) : Fin 10 := ⟨j.val+4,by omega⟩

theorem quadraticExponent_squareCoefficientSlot (j k : Fin 3) :
    quadraticExponent (squareCoefficientSlot j) k = if k=j then 2 else 0 := by
  revert j k
  decide

noncomputable def contactNormalTangents (p : TridiskQuadraticCoefficients) :
    Fin 4 → TridiskQuadraticCoefficients :=
  Fin.cases (outputPhase p) (coordinatePhaseTangent p)

private theorem sum_contactNormalTangents_coordinate (p : TridiskQuadraticCoefficients)
    (a : Fin 4 → ℝ) (i : Fin 10) :
    (∑ j, a j • contactNormalTangents p j) i =
      (((a 0+∑ j : Fin 3, a j.succ*(quadraticExponent i j:ℝ) : ℝ):ℂ)*I)*p i := by
  rw [Finset.sum_apply,Fin.sum_univ_succ]
  simp only [contactNormalTangents,Fin.cases_zero,Fin.cases_succ,
    Pi.smul_apply,Complex.real_smul,outputPhase,coordinatePhaseTangent]
  push_cast
  simp only [add_mul,Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The three coordinate-phase conditions are genuinely three additional
independent equations when the unmixed squares and a lower term occur. -/
theorem contactNormalTangents_independent (p : TridiskQuadraticCoefficients)
    (hSquares : ∀ j, p (squareCoefficientSlot j)≠0)
    (hLower : ∃ i, (∑ j,quadraticExponent i j)<2 ∧ p i≠0) :
    LinearIndependent ℝ (contactNormalTangents p) := by
  rw [Fintype.linearIndependent_iff]
  intro a hSum
  have hEq (i : Fin 10) (hi : p i≠0) :
      a 0+∑ j : Fin 3, a j.succ*(quadraticExponent i j:ℝ)=0 := by
    have h := congrFun hSum i
    rw [sum_contactNormalTangents_coordinate] at h
    change (((a 0+∑ j : Fin 3, a j.succ*(quadraticExponent i j:ℝ) : ℝ):ℂ)*I)*p i=0 at h
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi)).resolve_right I_ne_zero)
  have hJ (j : Fin 3) : a j.succ= -a 0/2 := by
    have h := hEq (squareCoefficientSlot j) (hSquares j)
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [quadraticExponent_squareCoefficientSlot,hkj])
      (by simp)] at h
    simp [quadraticExponent_squareCoefficientSlot] at h
    linarith
  obtain ⟨i,hi,hp⟩ := hLower
  have HL := hEq i hp
  simp_rw [hJ,← Finset.mul_sum] at HL
  have hLt : (∑ j : Fin 3,(quadraticExponent i j:ℝ))<2 := by exact_mod_cast hi
  have hProd : a 0*(2-∑ j : Fin 3,(quadraticExponent i j:ℝ))=0 := by nlinarith only [HL]
  have ha : a 0=0 := (mul_eq_zero.mp hProd).resolve_right (sub_ne_zero.mpr hLt.ne')
  intro j
  cases j using Fin.cases with
  | zero => exact ha
  | succ j => simp [hJ,ha]


end Tridisk.ContactGeometry
