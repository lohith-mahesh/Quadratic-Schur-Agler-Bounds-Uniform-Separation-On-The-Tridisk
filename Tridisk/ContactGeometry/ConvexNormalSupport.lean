import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Real dual support obtained by separation, followed by restriction to
the exposed face where a supporting vector is normed. -/

namespace Tridisk.ContactGeometry

open Set Module

/-- In a finite-dimensional real normed space the convex hull of a compact
set remains compact. Carathéodory bounds the lengths of the simplices. -/
theorem isCompact_finiteDimensional_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let C (n : Fin (Module.finrank ℝ E+2)) : Set E :=
    (fun wx : (Fin n.val → ℝ) × (Fin n.val → E) => ∑ i, wx.1 i • wx.2 i) ''
      (stdSimplex ℝ (Fin n.val) ×ˢ Set.pi univ fun _ => S)
  have hC (n : Fin (Module.finrank ℝ E+2)) : IsCompact (C n) := by
    apply ((isCompact_stdSimplex (Fin n.val)).prod (isCompact_univ_pi fun _ => hS)).image
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  suffices h : convexHull ℝ S=⋃ n,C n by rw [h]; exact isCompact_iUnion hC
  ext x
  constructor
  · intro hx
    obtain ⟨ι,inst,p,w,hSub,hAff,hPos,hSum,hRep⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI := inst
    have hCard := hAff.card_le_finrank_succ
    have hRank := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    let n : Fin (Module.finrank ℝ E+2) := ⟨Fintype.card ι,by omega⟩
    let e : ι ≃ Fin n.val := Fintype.equivFin ι
    let W (j : Fin n.val) := w (e.symm j)
    let P (j : Fin n.val) := p (e.symm j)
    refine Set.mem_iUnion.mpr ⟨n,⟨(W,P),⟨⟨fun j => (hPos _).le,?_⟩,?_⟩,?_⟩⟩
    · exact (e.symm.sum_comp w).trans hSum
    · exact Set.mem_pi.mpr fun j _ => hSub ⟨e.symm j,rfl⟩
    · exact (e.symm.sum_comp (fun i => w i • p i)).trans hRep
  · intro hx
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
    rcases hm with ⟨⟨w,p⟩,⟨hw,hp⟩,rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i hi => subset_convexHull ℝ S (Set.mem_pi.mp hp i (Set.mem_univ i)))

/-- In finite dimensions a continuous real normal pointwise dominated by
a closed convex hull of dual atoms already belongs to that hull. -/
theorem continuousNormal_mem_convexHull_of_eval_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Set (E →L[ℝ] ℝ))
    (hClosed : IsClosed (convexHull ℝ S)) (N : E →L[ℝ] ℝ)
    (hDom : ∀ x, ∃ L∈S, N x≤L x) : N∈convexHull ℝ S := by
  by_contra hn
  obtain ⟨G,r,hSmall,hBig⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hClosed hn
  let lift : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let g : Module.Dual ℝ (Module.Dual ℝ E) := G.toLinearMap.comp lift.toLinearMap
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℝ E).surjective g
  have hEval (L : E →L[ℝ] ℝ) : G L=L x := by
    have H := congrArg (fun f : Module.Dual ℝ (Module.Dual ℝ E) => f L.toLinearMap) hx
    change L x=G (lift L.toLinearMap) at H
    simpa [lift] using H.symm
  obtain ⟨L,hL,hDom⟩ := hDom x
  have hl := hSmall L (subset_convexHull ℝ S hL)
  rw [hEval] at hl hBig
  exact (not_lt_of_ge hDom) (hl.trans hBig)

/-- A convex combination norming a vector is supported solely on atoms
that norm the same vector. No closure or sign assumption on the vector
is needed. -/
theorem convexHull_normalized_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} (L : E →ₗ[ℝ] ℝ)
    (hS : ∀ y∈S,L y≤1) (hN : x∈convexHull ℝ S) (hx : L x=1) :
    x∈convexHull ℝ {y ∈ S | L y=1} := by
  classical
  obtain ⟨ι,inst,z,w,hSub,_,hPos,hSum,hRep⟩ := eq_pos_convex_span_of_mem_convexHull hN
  letI := inst
  have hNonneg (i : ι) : 0≤w i*(1-L (z i)) :=
    mul_nonneg (hPos i).le (sub_nonneg.mpr (hS _ (hSub ⟨i,rfl⟩)))
  have hZero : ∑ i,w i*(1-L (z i))=0 := by
    have H := congrArg L hRep
    simp only [map_sum,map_smul,smul_eq_mul,hx] at H
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hSum,H,sub_self]
  have hZ (i : ι) : L (z i)=1 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hNonneg i)).mp hZero i
      (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hPos i).ne')).symm
  rw [← hRep]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hPos i).le) hSum
    (fun i _ => subset_convexHull ℝ _ ⟨hSub ⟨i,rfl⟩,hZ i⟩)

end Tridisk.ContactGeometry
