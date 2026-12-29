import Tridisk.FiniteMoments.GramMaximum

/-!
# Pinned moment Grams

The last-degree inputs are absent from the shift tests. In particular a genuine
contraction orbit gives a feasible Gram without imposing any nilpotence.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped ComplexOrder Matrix InnerProductSpace

variable {d N j : ℕ} {G : Gram d N}

/-- Vectors supported on monomials of degree at most the given grade. -/
noncomputable def gradeCoefficients (d N j : ℕ) : Submodule ℂ (Vectors d N) where
  carrier := {x | ∀ a, j < degree a.val → x a = 0}
  add_mem' hx hy a ha := by simp [hx a ha, hy a ha]
  zero_mem' := by simp
  smul_mem' c x hx a ha := by simp [hx a ha]

@[simp] theorem mem_gradeCoefficients (x : Vectors d N) :
    x ∈ gradeCoefficients d N j ↔ ∀ a : DegreeBall d N, j < degree a.val → x a = 0 := Iff.rfl

/-- The partial shift form inequalities, written on zero-padded vectors.
At cutoff zero there are no shift constraints. -/
structure IsPinnedGram (G : Gram d N) : Prop where
  posSemidef : G.PosSemidef
  unitConstant : G (constantIndex d N) (constantIndex d N) = 1
  shiftEnergy : ∀ (i : Fin d) (x : Vectors d N),
    (∀ a : DegreeBall d N, N ≤ degree a.val → x a = 0) →
      gramEnergy G (vectorShift N i x) ≤ gramEnergy G x

theorem IsFeasibleGram.isPinned (hG : IsFeasibleGram G) : IsPinnedGram G :=
  ⟨hG.posSemidef, hG.unitConstant, fun i x _ => gramEnergy_vectorShift_le hG i x⟩

/-- Expand a degree-ball coefficient vector in the monomial basis. -/
theorem sum_coefficient_singles (x : Vectors d N) :
    (∑ a : DegreeBall d N, x a • (Pi.basisFun ℂ (DegreeBall d N)) a) = x := by
  classical
  exact (Pi.basisFun ℂ (DegreeBall d N)).sum_repr x

noncomputable def pinnedBasis (hG : IsPinnedGram G) (a : DegreeBall d N) :
    GramHilbert hG.posSemidef := by
  classical
  exact (gramKernel G).mkQ (Pi.single a 1)

noncomputable def pinnedUnit (hG : IsPinnedGram G) : GramHilbert hG.posSemidef :=
  pinnedBasis hG (constantIndex d N)

@[simp] theorem pinnedBasis_inner (hG : IsPinnedGram G) (a b : DegreeBall d N) :
    ⟪pinnedBasis hG a, pinnedBasis hG b⟫_ℂ = G a b := by
  classical
  rw [pinnedBasis, pinnedBasis]
  change @inner ℂ (GramHilbert hG.posSemidef) _
    (Submodule.Quotient.mk (Pi.single a 1)) (Submodule.Quotient.mk (Pi.single b 1)) = _
  rw [gramHilbert_inner_mk]
  simp [← Pi.single_star, Matrix.mulVec_single_one, single_one_dotProduct]

@[simp] theorem pinnedUnit_norm (hG : IsPinnedGram G) : ‖pinnedUnit hG‖ = 1 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (pinnedUnit hG)
  rw [pinnedUnit, pinnedBasis_inner, hG.unitConstant, RCLike.one_re] at h
  change ‖pinnedUnit hG‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg (pinnedUnit hG)]

noncomputable def pinnedMomentVector (hG : IsPinnedGram G) (p : Polynomial d) :
    GramHilbert hG.posSemidef :=
  (gramKernel G).mkQ (polynomialVector N p)

theorem pinnedMomentVector_norm_sq (hG : IsPinnedGram G) (p : Polynomial d) :
    ‖pinnedMomentVector hG p‖ ^ 2 = gramEnergy G (polynomialVector N p) := by
  rw [pinnedMomentVector, gramHilbert_norm_sq, Submodule.mkQ_apply, quotientEnergy_mk]

theorem pinnedMomentVector_eq_sum (hG : IsPinnedGram G) (p : Polynomial d) :
    pinnedMomentVector hG p =
      ∑ a : DegreeBall d N, polynomialVector N p a • pinnedBasis hG a := by
  classical
  unfold pinnedMomentVector
  conv_lhs => rw [← sum_coefficient_singles (polynomialVector N p)]
  simp only [map_sum, map_smul, pinnedBasis, Pi.basisFun_apply]

theorem degree_asFinsupp (a : Exponent d) :
    degree a = (asFinsupp a).sum (fun _ n => n) := by
  classical
  rw [Finsupp.sum_fintype]
  · simp [degree]
  · intro
    rfl

theorem polynomialVector_mem_grade (p : Polynomial d) (hp : p.totalDegree ≤ j) :
    polynomialVector N p ∈ gradeCoefficients d N j := by
  intro a ha
  rw [polynomialVector_apply]
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  exact (lt_of_le_of_lt hp ha).trans_eq (degree_asFinsupp a.val)

/-- The orbit map commutes with each shift on inputs strictly below the cutoff. -/
theorem orbitMap_partialShift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ContractionTuple d E) (v : E) (i : Fin d) (x : Vectors d N)
    (hx : ∀ a : DegreeBall d N, N ≤ degree a.val → x a = 0) :
    orbitMap N T v (vectorShift N i x) = T.operator i (orbitMap N T v x) := by
  classical
  conv_lhs => rw [← sum_coefficient_singles x]
  conv_rhs => rw [← sum_coefficient_singles x]
  simp only [map_sum, map_smul, Pi.basisFun_apply, vectorShift_single, orbitMap_single,
    one_smul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : degree a.val < N
  · have h : degree (a.val + coordinate i) ≤ N := by simp; omega
    rw [advance, dif_pos h]
    simp [orbitMap_single, monomialOrbit_add_coordinate]
  · simp [hx a (le_of_not_gt ha)]

/-- A genuine contraction orbit always meets the pinned, partial shift tests. -/
theorem orbitGram_isPinned {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ContractionTuple d E) (v : E) (hv : ‖v‖ = 1) :
    IsPinnedGram (orbitGram N T v) := by
  refine ⟨orbitGram_posSemidef T v, ?_, fun i x hx => ?_⟩
  · simp [orbitGram, constantIndex, inner_self_eq_norm_sq_to_K, hv]
  · simp only [gramEnergy, orbitGram_inner, orbitMap_partialShift T v i x hx,
      inner_self_eq_norm_sq]
    change RCLike.re ⟪T.operator i (orbitMap N T v x), T.operator i (orbitMap N T v x)⟫_ℂ ≤
      RCLike.re ⟪(orbitMap N T v) x, (orbitMap N T v) x⟫_ℂ
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine ((T.operator i).le_opNorm _).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (T.contractive i) (norm_nonneg (orbitMap N T v x))

theorem orbitGram_polynomial_energy_pinned {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ContractionTuple d E) (v : E) (p : Polynomial d) (hp : p.totalDegree ≤ N) :
    gramEnergy (orbitGram N T v) (polynomialVector N p) = ‖evaluate p T v‖ ^ 2 := by
  classical
  unfold gramEnergy
  rw [orbitGram_inner]
  change RCLike.re ⟪(orbitMap N T v) (polynomialVector N p),
    (orbitMap N T v) (polynomialVector N p)⟫_ℂ = _
  rw [inner_self_eq_norm_sq]
  congr 2
  rw [← evaluationHom_eq_evaluate]
  have he : evaluationHom T p = ∑ m ∈ p.support,
      evaluationHom T (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [he, ContinuousLinearMap.sum_apply]
  rw [← sum_coefficient_singles (polynomialVector N p), map_sum]
  let f : Finset (DegreeBall d N) := Finset.univ.filter
    fun a => asFinsupp a.val ∈ p.support
  have hfilter : ∑ a : DegreeBall d N,
      orbitMap N T v (polynomialVector N p a • (Pi.basisFun ℂ (DegreeBall d N)) a) =
      ∑ a ∈ f, orbitMap N T v (polynomialVector N p a • (Pi.basisFun ℂ (DegreeBall d N)) a) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have hna : asFinsupp a.val ∉ p.support := by simpa [f] using ha
    simp [polynomialVector_apply, ← show asFinsupp a.val =
      Finsupp.equivFunOnFinite.symm a.val from rfl, MvPolynomial.not_mem_support_iff.mp hna]
  rw [hfilter]
  refine Finset.sum_bij (fun a _ => asFinsupp a.val) ?_ ?_ ?_ ?_
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ hab
    exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hab)
  · intro m hm
    have hd : degree (m : Exponent d) ≤ N := by
      rw [degree_asFinsupp, show asFinsupp (m : Exponent d) = m from
        Finsupp.equivFunOnFinite.symm_apply_apply m]
      exact (MvPolynomial.le_totalDegree hm).trans hp
    let a : DegreeBall d N := ⟨m, hd⟩
    have ha : asFinsupp a.val = m := Finsupp.equivFunOnFinite.symm_apply_apply m
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ hm⟩, ha⟩
  · intro a _
    rw [Pi.basisFun_apply, map_smul, orbitMap_single, one_smul,
      evalHom_monomial_eq_smul, ContinuousLinearMap.smul_apply, polynomialVector_apply]
    rfl

end Tridisk.FiniteMoments
