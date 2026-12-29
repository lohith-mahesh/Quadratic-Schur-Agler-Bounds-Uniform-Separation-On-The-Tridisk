import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Polynomial evaluation on the polydisk and on commuting contraction tuples.
The operator supremum is extended-valued. A statement that it is finite is
therefore a bound to prove, not an assumption built into the definition. -/

namespace Tridisk

open scoped ENNReal

abbrev Polynomial (d : ℕ) := MvPolynomial (Fin d) ℂ

def ClosedPolydisk (d : ℕ) := {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1}

def Torus (d : ℕ) := {z : Fin d → ℂ | ∀ i, ‖z i‖ = 1}

theorem torus_subset_closedPolydisk (d : ℕ) : Torus d ⊆ ClosedPolydisk d :=
  fun _ hz i => le_of_eq (hz i)

abbrev Operator (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

structure ContractionTuple (d : ℕ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] where
  operator : Fin d → Operator E
  contractive : ∀ i, ‖operator i‖ ≤ 1
  commutes : ∀ i j, Commute (operator i) (operator j)

noncomputable def torusNorm {d : ℕ} (p : Polynomial d) : ℝ≥0∞ :=
  ⨆ z : Torus d, ENNReal.ofReal ‖MvPolynomial.eval z.val p‖

noncomputable def polydiskNorm {d : ℕ} (p : Polynomial d) : ℝ≥0∞ :=
  ⨆ z : ClosedPolydisk d, ENNReal.ofReal ‖MvPolynomial.eval z.val p‖

theorem torusNorm_le_polydiskNorm {d : ℕ} (p : Polynomial d) :
    torusNorm p ≤ polydiskNorm p := by
  refine iSup_le fun z => ?_
  exact le_iSup (fun w : ClosedPolydisk d => ENNReal.ofReal ‖MvPolynomial.eval w.val p‖)
    ⟨z.val, torus_subset_closedPolydisk d z.property⟩

/-- Evaluate each monomial in coordinate order. The tuple type records pairwise
commutation, so this convention does not enlarge the operator test class. -/
noncomputable def evaluate {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Polynomial d) (T : ContractionTuple d E) : Operator E :=
  p.sum fun m c => c • (List.ofFn fun i : Fin d => T.operator i ^ m i).prod

/-- Every such evaluation embeds into the supremum; no finite-dimensional or
nilpotence hypothesis is imposed here. -/
noncomputable def schurAglerNorm {d : ℕ} (p : Polynomial d) : ℝ≥0∞ :=
  sSup {x | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : CompleteSpace E) (T : ContractionTuple d E), x = ENNReal.ofReal ‖evaluate p T‖}

theorem evaluation_le_schurAglerNorm {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (p : Polynomial d) (T : ContractionTuple d E) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ schurAglerNorm p :=
  le_sSup ⟨E, inferInstance, inferInstance, inferInstance, T, rfl⟩

end Tridisk
