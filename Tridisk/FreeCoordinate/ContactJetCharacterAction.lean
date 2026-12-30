import Tridisk.FreeCoordinate.ContactSymmetrySpaces

/-! # The two independent coefficient involutions -/

namespace Tridisk.FreeCoordinate

noncomputable section

def jetSwapAction (a : JetCoefficients) : JetCoefficients :=
  (swapJetCoefficients a.1, swapJetCoefficients a.2)

def jetConjAction (a : JetCoefficients) : JetCoefficients := (a.1,-a.2)

theorem jetSwapAction_involutive : Function.Involutive jetSwapAction := by
  intro a
  apply Prod.ext <;> funext j <;> fin_cases j <;> simp [jetSwapAction,swapJetCoefficients]

theorem jetConjAction_involutive : Function.Involutive jetConjAction := by
  intro a
  simp [jetConjAction]

theorem jetSwap_conj_commute : Function.Commute jetSwapAction jetConjAction := by
  intro a
  simp [jetSwapAction,jetConjAction]

theorem jetSwapAction_ne_id : jetSwapAction ≠ id := by
  intro h
  let a : JetCoefficients := (oddJetPart (fun _ => 1),0)
  have hv := congrArg (fun a : JetCoefficients => a.1 1) (congr_fun h a)
  simp [a,jetSwapAction,swapJetCoefficients,oddJetPart] at hv
  change (-1 : ℝ) = 1 at hv
  norm_num at hv

theorem jetConjAction_ne_id : jetConjAction ≠ id := by
  intro h
  let a : JetCoefficients := (0,evenJetPart (fun _ => 1))
  have hv := congrArg (fun a : JetCoefficients => a.2 0) (congr_fun h a)
  norm_num [a,jetConjAction,evenJetPart] at hv

theorem jetSwapAction_ne_jetConjAction : jetSwapAction ≠ jetConjAction := by
  intro h
  let a : JetCoefficients := (oddJetPart (fun _ => 1),0)
  have hv := congrArg (fun a : JetCoefficients => a.1 1) (congr_fun h a)
  simp [a,jetSwapAction,jetConjAction,swapJetCoefficients,oddJetPart] at hv
  change (-1 : ℝ) = 1 at hv
  norm_num at hv

private theorem zero_of_self_eq_neg (a : JetPart) (h : a = -a) : a = 0 := by
  funext j
  have hj : a j = -a j := congr_fun h j
  change a j = 0
  linarith only [hj]

/-- The dimensions of `jetCharacterSpace` are those of the simultaneous
real characters for swap-negation and coefficient conjugation. -/
theorem mem_jetCharacterSpace_iff (a : JetCoefficients) (se ce : Bool) :
    a ∈ jetCharacterSpace se ce ↔
      jetSwapAction a = (if se then (1 : ℝ) else -1) • a ∧
      jetConjAction a = (if ce then (1 : ℝ) else -1) • a := by
  let s := if se then (1 : ℝ) else -1
  cases ce
  · change ((a.1 ∈ (⊥ : Submodule ℝ JetPart)) ∧ a.2 ∈ jetSignSpace s) ↔
      jetSwapAction a = s • a ∧ jetConjAction a = (-1 : ℝ) • a
    constructor
    · rintro ⟨ha,hb⟩
      have ha₀ : a.1 = 0 := (Submodule.mem_bot ℝ).mp ha
      have hb' : swapJetCoefficients a.2 = s • a.2 := hb
      refine ⟨Prod.ext ?_ hb',?_⟩
      · change swapJetCoefficients a.1 = s • a.1
        simp [ha₀]
      · rw [neg_one_smul]
        exact Prod.ext (by simp [ha₀,jetConjAction]) rfl
    · rintro ⟨hs,hc⟩
      rw [neg_one_smul] at hc
      have ha : a.1 = -a.1 := congrArg Prod.fst hc
      exact ⟨(Submodule.mem_bot ℝ).mpr (zero_of_self_eq_neg _ ha),congrArg Prod.snd hs⟩
  · change (a.1 ∈ jetSignSpace s ∧ a.2 ∈ (⊥ : Submodule ℝ JetPart)) ↔
      jetSwapAction a = s • a ∧ jetConjAction a = (1 : ℝ) • a
    constructor
    · rintro ⟨ha,hb⟩
      have hb₀ : a.2 = 0 := (Submodule.mem_bot ℝ).mp hb
      have ha' : swapJetCoefficients a.1 = s • a.1 := ha
      refine ⟨Prod.ext ha' ?_,?_⟩
      · change swapJetCoefficients a.2 = s • a.2
        simp [hb₀]
      · rw [one_smul]
        exact Prod.ext rfl (by simp [hb₀,jetConjAction])
    · rintro ⟨hs,hc⟩
      rw [one_smul] at hc
      have hb : -a.2 = a.2 := congrArg Prod.snd hc
      exact ⟨congrArg Prod.fst hs,(Submodule.mem_bot ℝ).mpr (zero_of_self_eq_neg _ hb.symm)⟩

end

end Tridisk.FreeCoordinate
