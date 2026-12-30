import Tridisk.ContactGeometry.ContactPhaseTangents
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! A Carathéodory bound for normalized contact functionals. Linear
annihilation lowers the dimension before affine normalization is counted. -/

namespace Tridisk.ContactGeometry

open Set Module Complex


private theorem independent_of_affine_normalization {E ι : Type*} [AddCommGroup E]
    [Module ℝ E] [Fintype ι] {v : ι → E} (c : E →ₗ[ℝ] ℝ) (hc : ∀ i,c (v i)=1)
    (hA : AffineIndependent ℝ v) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have H := congrArg c hw
  have hsum : ∑ j,w j=0 := by
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul,hc,mul_one] using H
  exact hA.eq_zero_of_sum_eq_zero hsum hw i (Finset.mem_univ _)

private theorem independentFamily_card_le_dim {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι] {v : ι → V}
    (h : LinearIndependent ℝ v) : Fintype.card ι ≤ Module.finrank ℝ V := by
  calc
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := (finrank_span_eq_card h).symm
    _ ≤ _ := Submodule.finrank_le _

private theorem annihilator_finset_card_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (t : Finset (Module.Dual ℝ E))
    (hW : ∀ L∈t, L∈W.dualAnnihilator)
    (hl : LinearIndependent ℝ (fun x : t => (x : Module.Dual ℝ E))) :
    t.card + Module.finrank ℝ W ≤ Module.finrank ℝ E := by
  let a (i : t) : W.dualAnnihilator := ⟨i.val,hW i.val i.property⟩
  have hb : LinearIndependent ℝ a := by
    apply LinearIndependent.of_comp W.dualAnnihilator.subtype
    exact hl
  letI : FiniteDimensional ℝ (Module.Dual ℝ E) :=
    Subspace.instModuleDualFiniteDimensional (K := ℝ) (V := E)
  letI : FiniteDimensional ℝ W.dualAnnihilator :=
    FiniteDimensional.of_injective W.dualAnnihilator.subtype Subtype.val_injective
  have hcard' : Fintype.card t≤Module.finrank ℝ W.dualAnnihilator :=
    independentFamily_card_le_dim (v := a) hb
  have hcard : t.card≤Module.finrank ℝ W.dualAnnihilator := by
    simpa only [Fintype.card_coe] using hcard'
  calc
    _ ≤ Module.finrank ℝ W.dualAnnihilator+Module.finrank ℝ W :=
      Nat.add_le_add_right hcard _
    _ = _ := (Nat.add_comm _ _).trans (Subspace.finrank_add_finrank_dualAnnihilator_eq W)

/-- A real dual convex combination supported on an affine plane of
normalized atoms has a support of size at most the dimension of the
annihilator containing those atoms. -/
theorem convex_support_card_le_annihilator {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (p : E)
    {S : Set (Module.Dual ℝ E)} {N : Module.Dual ℝ E}
    (hW : S ⊆ W.dualAnnihilator) (hNorm : ∀ L∈S, L p=1)
    (hN : N∈convexHull ℝ S) :
    ∃ t : Finset (Module.Dual ℝ E), (t : Set (Module.Dual ℝ E))⊆S ∧
      N∈convexHull ℝ (t : Set (Module.Dual ℝ E)) ∧
      t.card + Module.finrank ℝ W ≤ Module.finrank ℝ E := by
  classical
  let t := Caratheodory.minCardFinsetOfMemConvexHull hN
  have ht : (t : Set (Module.Dual ℝ E))⊆S :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hN
  have ha : AffineIndependent ℝ (fun x : t => (x : Module.Dual ℝ E)) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hN
  have hl : LinearIndependent ℝ (fun x : t => (x : Module.Dual ℝ E)) :=
    independent_of_affine_normalization (Module.Dual.eval ℝ E p)
      (fun x => hNorm x.val (ht x.property)) ha
  exact ⟨t,ht,Caratheodory.mem_minCardFinsetOfMemConvexHull hN,
    annihilator_finset_card_le W t (fun x hx => hW (ht hx)) hl⟩

private theorem tridiskQuadraticCoefficients_finrank :
    Module.finrank ℝ TridiskQuadraticCoefficients = 20 := by
  simp [TridiskQuadraticCoefficients,Module.finrank_pi_fintype]

/-- For normalized real contact functionals, annihilation of the nonzero
output-phase tangent reduces the support bound from twenty to nineteen. -/
theorem convex_contact_support_card_le_nineteen {p : TridiskQuadraticCoefficients}
    (hp : p≠0) {S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)}
    {N : Module.Dual ℝ TridiskQuadraticCoefficients}
    (hPhase : ∀ L∈S, L (outputPhase p)=0) (hNorm : ∀ L∈S, L p=1)
    (hN : N∈convexHull ℝ S) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆S ∧
        N∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧ t.card≤19 := by
  let W := ℝ ∙ outputPhase p
  have hNonzero : outputPhase p≠0 := by
    intro h
    apply hp
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left I_ne_zero
  have hW : S⊆W.dualAnnihilator := by
    intro L hL
    change L∈W.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hw
    rw [← hr,map_smul,hPhase L hL,smul_zero]
  obtain ⟨t,ht,hMem,hCard⟩ := convex_support_card_le_annihilator W p hW hNorm hN
  have hdim : Module.finrank ℝ W=1 := finrank_span_singleton hNonzero
  rw [hdim,tridiskQuadraticCoefficients_finrank] at hCard
  exact ⟨t,ht,hMem,by omega⟩

/-- If all squares and one lower coefficient survive, the three independent
coordinate tangents give the sharper sixteen-contact support bound. -/
theorem convex_contact_support_card_le_sixteen {p : TridiskQuadraticCoefficients}
    (hSquares : ∀ j, p (squareCoefficientSlot j)≠0)
    (hLower : ∃ i, (∑ j,quadraticExponent i j)<2 ∧ p i≠0)
    {S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)}
    {N : Module.Dual ℝ TridiskQuadraticCoefficients}
    (hPhase : ∀ L∈S, ∀ j, L (contactNormalTangents p j)=0) (hNorm : ∀ L∈S, L p=1)
    (hN : N∈convexHull ℝ S) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆S ∧
        N∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧ t.card≤16 := by
  let W := Submodule.span ℝ (Set.range (contactNormalTangents p))
  have hW : S⊆W.dualAnnihilator := by
    intro L hL
    change L∈W.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have hspan : W≤LinearMap.ker L := by
      change Submodule.span ℝ (Set.range (contactNormalTangents p))≤LinearMap.ker L
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hPhase L hL j)
    exact LinearMap.mem_ker.mp (hspan hw)
  obtain ⟨t,ht,hMem,hCard⟩ := convex_support_card_le_annihilator W p hW hNorm hN
  have hdim : Module.finrank ℝ W=4 := by
    simpa using (finrank_span_eq_card (contactNormalTangents_independent p hSquares hLower))
  rw [hdim,tridiskQuadraticCoefficients_finrank] at hCard
  exact ⟨t,ht,hMem,by omega⟩

end Tridisk.ContactGeometry
