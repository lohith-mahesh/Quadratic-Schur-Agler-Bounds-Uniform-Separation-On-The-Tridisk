import Tridisk.Homogeneous.QuadraticLowerBound
import Tridisk.FiniteMoments.SpectralGrid

/-! The literal mixed Gram witness in the manuscript's exact lower grid test. -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators ComplexOrder

/-- The unit vector at the input grade of the equilateral witness. -/
noncomputable def manuscriptGridInput : ThreeGradeSpace (Fin 2) :=
  EuclideanSpace.single none 1

private noncomputable def manuscriptGridOutput : ThreeGradeSpace (Fin 2) :=
  EuclideanSpace.single (some none) 1

private theorem manuscriptGridInput_norm : ‖manuscriptGridInput‖ = 1 := by
  simp [manuscriptGridInput]

private theorem manuscriptGrid_nilpotent : MonomialNilpotent equilateralTuple 2 := by
  apply (jointlyNilpotent_iff equilateralTuple).mp
  intro l hl
  obtain _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ := l <;> simp at hl
  simp only [List.map_cons, List.prod_cons, ← mul_assoc, equilateralTuple, varopoulosTuple,
    varopoulosFinite_triple, zero_mul]

/-- The three degree blocks, before the manuscript mixes in the positive diagonal. -/
noncomputable def manuscriptGridBase : Gram 3 2 :=
  orbitGram 2 equilateralTuple manuscriptGridInput

theorem manuscriptGridBase_feasible : IsFeasibleGram manuscriptGridBase :=
  orbitGram_feasible equilateralTuple manuscriptGridInput manuscriptGridInput_norm
    manuscriptGrid_nilpotent

private def index₀ : DegreeBall 3 2 := constantIndex 3 2
private def index₁ (i : Fin 3) : DegreeBall 3 2 := ⟨coordinate i, by simp⟩
private def index₂ (i j : Fin 3) : DegreeBall 3 2 :=
  ⟨coordinate i + coordinate j, by simp [degree_add]⟩

private noncomputable def middleVector (i : Fin 3) : ThreeGradeSpace (Fin 2) :=
  (WithLp.equiv 2 _).symm fun
    | none => 0
    | some none => 0
    | some (some k) => equilateralVector i k

private theorem orbit₀ :
    monomialOrbit equilateralTuple manuscriptGridInput index₀.val = manuscriptGridInput := by
  exact monomialOrbit_zero _ _

private theorem orbit₁ (i : Fin 3) :
    monomialOrbit equilateralTuple manuscriptGridInput (index₁ i).val = middleVector i := by
  change monomialOrbit _ _ (coordinate i) = _
  rw [← zero_add (coordinate i), monomialOrbit_add_coordinate, monomialOrbit_zero]
  ext1 k
  rcases k with _ | (_ | k) <;>
    simp [middleVector, equilateralTuple, varopoulosTuple,
      manuscriptGridInput]
  rfl

private theorem orbit₂ (i j : Fin 3) :
    monomialOrbit equilateralTuple manuscriptGridInput (index₂ i j).val =
      (equilateralGram i j : ℂ) • manuscriptGridOutput := by
  change monomialOrbit _ _ (coordinate i + coordinate j) = _
  rw [monomialOrbit_add_coordinate, show coordinate i = (index₁ i).val from rfl, orbit₁]
  ext1 k
  rcases k with _ | (_ | k) <;>
    simp [middleVector, equilateralTuple, varopoulosTuple,
      manuscriptGridOutput, equilateralGram, mul_comm]
  rfl

private theorem exhaustive_indices (a : DegreeBall 3 2) :
    a = index₀ ∨ (∃ i, a = index₁ i) ∨ ∃ i j, a = index₂ i j := by
  have hd : a.val 0 + a.val 1 + a.val 2 ≤ 2 := by
    simpa [degree, Fin.sum_univ_three] using a.property
  have h₀ : a.val 0 ≤ 2 := by omega
  have h₁ : a.val 1 ≤ 2 := by omega
  have h₂ : a.val 2 ≤ 2 := by omega
  interval_cases h0 : a.val 0 <;> interval_cases h1 : a.val 1 <;>
    interval_cases h2 : a.val 2 <;> try omega
  all_goals first
    | left; apply Subtype.ext; funext i; fin_cases i <;> simp [index₀, constantIndex, h0, h1, h2] <;> done
    | right; left; first
      | refine ⟨0, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₁, coordinate, h0, h1, h2] <;> done
      | refine ⟨1, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₁, coordinate, h0, h1, h2] <;> done
      | refine ⟨2, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₁, coordinate, h0, h1, h2] <;> done
    | right; right; first
      | refine ⟨0, 0, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done
      | refine ⟨0, 1, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done
      | refine ⟨0, 2, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done
      | refine ⟨1, 1, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done
      | refine ⟨1, 2, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done
      | refine ⟨2, 2, ?_⟩; apply Subtype.ext; funext i; fin_cases i <;> simp [index₂, coordinate, h0, h1, h2] <;> done

private theorem deg₀ : degree index₀.val = 0 := by simp [index₀, constantIndex]
private theorem deg₁ (i : Fin 3) : degree (index₁ i).val = 1 := by simp [index₁]
private theorem deg₂ (i j : Fin 3) : degree (index₂ i j).val = 2 := by simp [index₂]

private theorem index₁_eq (i j : Fin 3) : index₁ i = index₁ j ↔ i = j := by
  constructor
  · intro h
    have hx := congrArg (fun a : DegreeBall 3 2 => a.val i) h
    by_contra hne
    simpa [index₁, coordinate, hne] using hx
  · rintro rfl
    rfl

private theorem index₂_square (i j : Fin 3) : (∃ k, index₂ i j = index₂ k k) ↔ i = j := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hij
    have h := congrArg (fun a : DegreeBall 3 2 => a.val i) hk
    change ((if i = i then 1 else 0) + (if i = j then 1 else 0) : ℕ) =
      (if i = k then 1 else 0) + (if i = k then 1 else 0) at h
    split_ifs at h <;> omega
  · rintro rfl
    exact ⟨i, rfl⟩

/-- Entries of the block-diagonal matrix printed in the exact lower test of §9.1. -/
noncomputable def manuscriptGridBlockEntry (a b : DegreeBall 3 2) : ℂ := by
  classical
  exact if degree a.val ≠ degree b.val then 0 else
    if degree a.val = 0 then 1 else
    if degree a.val = 1 then (if a = b then 1 else -1/2) else
    (if ∃ i, a = index₂ i i then 1 else -1/2) *
      (if ∃ i, b = index₂ i i then 1 else -1/2)

theorem manuscriptGridBase_entry (a b : DegreeBall 3 2) :
    manuscriptGridBase a b = manuscriptGridBlockEntry a b := by
  classical
  have hg (i k : Fin 3) :
      (equilateralVector i 0 : ℂ) * (equilateralVector k 0 : ℂ) +
        (equilateralVector i 1 : ℂ) * (equilateralVector k 1 : ℂ) =
        if i = k then 1 else -(1/2) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [show equilateralVector i 0 * equilateralVector k 0 +
        equilateralVector i 1 * equilateralVector k 1 = equilateralGram i k by
        simp [equilateralGram, Fin.sum_univ_two], equilateralGram_entry]
    by_cases h : i = k <;> simp [h]
  have hn (v : Option (Fin 2)) : (none : Option (Option (Fin 2))) ≠ some v := by simp
  have hs (v : Fin 2) : (some v : Option (Fin 2)) ≠ none := by simp
  rcases exhaustive_indices a with ha | ⟨i, ha⟩ | ⟨i,j,ha⟩ <;>
    rcases exhaustive_indices b with hb | ⟨k,hb⟩ | ⟨k,l,hb⟩ <;>
    subst a <;> subst b <;>
    simp only [manuscriptGridBase, orbitGram, orbit₀, orbit₁, orbit₂]
  all_goals
    simp [manuscriptGridBlockEntry, deg₀, deg₁, deg₂,
      manuscriptGridInput, manuscriptGridOutput, middleVector,
      PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_option, index₁_eq, index₂_square,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, equilateralGram_entry, mul_comm,
      inner_smul_left, inner_smul_right]
  all_goals try exact hg _ _
  all_goals try simp [hn, hs, reduceCtorEq]
  all_goals try (split_ifs <;> norm_num [hn, hs, reduceCtorEq, map_ofNat])
  all_goals try (intro h; exact Option.noConfusion h)
  all_goals simp [hg, *]

private theorem manuscriptGridBase_objective :
    gramEnergy manuscriptGridBase (polynomialVector 2 equilateralPolynomial) =
      (3*(alpha+1))^2 := by
  rw [manuscriptGridBase, orbitGram_polynomial_energy _ _ manuscriptGrid_nilpotent,
    equilateralPolynomial, equilateralTuple, evaluate_quadraticPolynomial_varopoulosTuple,
    ContinuousLinearMap.smul_apply, norm_smul]
  have hcorner : ‖threeGradeCorner manuscriptGridInput‖ = 1 := by
    simp [threeGradeCorner, manuscriptGridInput, ContinuousLinearMap.smulRight_apply]
  rw [hcorner, mul_one]
  have hp : quadraticPairing (symmetricCoefficients (alpha : ℂ) (-1))
      (fun i k => (equilateralVector i k : ℂ)) = equilateralPair (alpha : ℂ) (-1) := by
    simp only [quadraticPairing, equilateralPair, symmetricCoefficients]
    simp [equilateralGram]
  change ‖quadraticPairing _ (fun i k => (equilateralVector i k : ℂ))‖ ^ 2 = _
  rw [hp, equilateralPair_pos alpha (by linarith only [alpha_bounds.1])]

open MvPolynomial

private def threeFinTupleEquiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun b := (b 0,b 1,b 2)
  invFun b := ![b.1,b.2.1,b.2.2]
  left_inv b := by funext j; fin_cases j <;> rfl
  right_inv b := rfl

private def exponentOfBox (b : Fin 3 → Fin 3) : Exponent 3 :=
  fun j => (b j).val

private theorem manuscriptGridQuadraticExpansion :
    equilateralPolynomial =
      (∑ i : Fin 3, MvPolynomial.monomial (Finsupp.single i 2) (alpha : ℂ)) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (-2) +
      MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (-2) := by
  classical
  simp only [equilateralPolynomial, quadraticPolynomial, Fin.sum_univ_three,
    symmetricCoefficients, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
    MvPolynomial.C_mul_monomial]
  have hr (i : Fin 3) : Finsupp.single i (1 : ℕ) + Finsupp.single i 1 = Finsupp.single i 2 := by
    rw [← Finsupp.single_add]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [hr, if_pos rfl, h01, h02, h12, Ne.symm h01, Ne.symm h02,
    Ne.symm h12, if_false]
  rw [show (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 by exact add_comm _ _,
    show (Finsupp.single (2 : Fin 3) 1 + Finsupp.single 0 1) =
      Finsupp.single 0 1 + Finsupp.single 2 1 by exact add_comm _ _,
    show (Finsupp.single (2 : Fin 3) 1 + Finsupp.single 1 1) =
      Finsupp.single 1 1 + Finsupp.single 2 1 by exact add_comm _ _]
  have htwo (m : Fin 3 →₀ ℕ) : MvPolynomial.monomial m (-2 : ℂ) =
      MvPolynomial.monomial m (-1) + MvPolynomial.monomial m (-1) := by
    rw [show (-2 : ℂ) = -1 + -1 by norm_num, map_add]
  simp only [htwo]
  abel_nf <;> simp only [add_assoc, add_left_comm, add_comm]

set_option maxHeartbeats 2000000 in
private theorem manuscriptGrid_diagonal_objective_aux :
    ∑ b : Fin 3 → Fin 3,
      (1/2 : ℝ) ^ degree (exponentOfBox b) *
      ‖equilateralPolynomial.coeff (asFinsupp (exponentOfBox b))‖ ^ 2 =
      (3*alpha^2+12)/4 := by
  rw [← Fintype.sum_equiv threeFinTupleEquiv.symm
    (fun b => (1/2 : ℝ) ^ degree (exponentOfBox (threeFinTupleEquiv.symm b)) *
      ‖equilateralPolynomial.coeff (asFinsupp (exponentOfBox (threeFinTupleEquiv.symm b)))‖ ^ 2)
    _ (fun _ => rfl)]
  change ∑ b : Fin 3 × Fin 3 × Fin 3, (1/2 : ℝ) ^
      degree (exponentOfBox ![b.1,b.2.1,b.2.2]) *
      ‖equilateralPolynomial.coeff (asFinsupp (exponentOfBox ![b.1,b.2.1,b.2.2]))‖^2 = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [exponentOfBox, degree, Fin.sum_univ_three, manuscriptGridQuadraticExpansion,
    MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.add_apply, Finsupp.single_apply,
    asFinsupp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Fin.ext_iff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private theorem manuscriptGridDiagonal_half_defect (i : Fin 3) (x : Box 3 → ℂ) :
    energy (diagonalMetric (1/2)) (wrap 0 i x) + sumNormSq x / 64 ≤
      energy (diagonalMetric (1/2)) x := by
  classical
  have hs : sumNormSq x = ∑ b, ‖x (previous i b)‖ ^ 2 := by
    unfold sumNormSq
    symm
    exact Fintype.sum_equiv (previous i) _ _ (fun _ => rfl)
  have ht : energy (diagonalMetric (1/2)) x =
      ∑ b, diagonalWeight (1/2) (previous i b) * ‖x (previous i b)‖ ^ 2 := by
    rw [diagonalMetric_energy]
    symm
    exact Fintype.sum_equiv (previous i) _ _ (fun _ => rfl)
  have hs' : sumNormSq x / 64 = ∑ b, ‖x (previous i b)‖ ^ 2 * (1/64) := by
    rw [hs, div_eq_mul_inv, Finset.sum_mul, one_div]
  rw [ht, hs', diagonalMetric_energy, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  have hd (v : Box 3) : (1/64 : ℝ) ≤ diagonalWeight (1/2) v := by
    have hv : total v ≤ 6 := by simpa using total_le v
    calc
      (1/64 : ℝ) = (1/2 : ℝ)^6 := by norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hv
  by_cases h : b i = 0
  · simp only [wrap, LinearMap.coe_mk, AddHom.coe_mk, h, if_true, zero_mul, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hd (previous i b)) (sq_nonneg _)
  · simp only [wrap, LinearMap.coe_mk, AddHom.coe_mk, h, if_false, one_mul]
    have hweight : diagonalWeight (1/2) b = diagonalWeight (1/2) (previous i b) * (1/2) := by
      change (1/2 : ℝ) ^ total b = (1/2 : ℝ) ^ total (previous i b) * (1/2)
      rw [← total_previous i b h, pow_succ]
    have hbound := mul_le_mul_of_nonneg_right (hd b) (sq_nonneg ‖x (previous i b)‖)
    rw [hweight] at hbound ⊢
    linarith only [hbound]

/-- The exact metric of the manuscript's m=3, r=2⁻¹⁹ example. -/
noncomputable def manuscriptGridMetric : Matrix (Box 3) (Box 3) ℂ :=
  mix (1/2) (1/10^12) (extendGram manuscriptGridBase)

theorem manuscriptGridMetric_psd : manuscriptGridMetric.PosSemidef :=
  mix_psd _ _ _ (extendGram_psd manuscriptGridBase_feasible.posSemidef)
    (by norm_num) (by norm_num) (by norm_num)

theorem manuscriptGridMetric_contractive (i : Fin 3) (x : Box 3 → ℂ) :
    energy manuscriptGridMetric (wrap (((1/2^19 : ℝ) : ℂ)^3) i x) ≤
      energy manuscriptGridMetric x := by
  let η : ℝ := 1/10^12
  let w : ℝ := (1/2^19)^3
  let G := extendGram manuscriptGridBase
  have hη : 0 ≤ η := by norm_num [η]
  have h1η : 0 ≤ 1-η := by norm_num [η]
  have hM := mix_entry_le (1/2) η G (extendGram_entry_le manuscriptGridBase_feasible)
    (by norm_num) (by norm_num) hη (by norm_num [η])
  have hw : 0 ≤ w := by norm_num [w]
  have hcard : (Fintype.card (Box 3) : ℝ) = 27 := by norm_num [Box, Fintype.card_fun]
  rw [← Complex.ofReal_pow]
  change energy (mix (1/2) η G) (wrap ((w : ℝ) : ℂ) i x) ≤ energy (mix (1/2) η G) x
  rw [wrap_split]
  refine (energy_wrap_le hM w hw (wrapZero_sumNorm_le i x) (wrapEdge_sumNorm_le i x)).trans ?_
  rw [hcard, energy_mix, energy_mix]
  have hstrict := mul_le_mul_of_nonneg_left (manuscriptGridDiagonal_half_defect i x) hη
  have hold := mul_le_mul_of_nonneg_left
    (extendGram_unwrapped manuscriptGridBase manuscriptGridBase_feasible i x) h1η
  have hcost : (2*w+w^2)*27 ≤ 81*(1/2^57 : ℝ) := by norm_num [w]
  have hroom : 81*(1/2^57 : ℝ) ≤ η/64 := by norm_num [η]
  have hmargin := mul_le_mul_of_nonneg_right (hcost.trans hroom) (sumNormSq_nonneg x)
  have heq : η * (sumNormSq x / 64) = η / 64 * sumNormSq x := by ring
  rw [mul_add, heq] at hstrict
  exact (add_le_add_left hmargin _).trans (by
    rw [add_assoc]
    exact add_le_add hold hstrict)

private theorem manuscriptGrid_polynomialBox_apply (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (b : Box 3) :
    polynomialBox 2 p b = p.coeff (asFinsupp (exponentOfBox b)) := by
  classical
  by_cases h : degree (exponentOfBox b) ≤ 2
  · let a : DegreeBall 3 2 := ⟨exponentOfBox b,h⟩
    have ha : ballEmbedding 2 a = b := by funext j; rfl
    have hf := congrFun (polynomialBox_restrict 2 p) a
    simpa only [Function.comp_apply, ha, polynomialVector_apply] using hf
  · have hc : p.coeff (asFinsupp (exponentOfBox b)) = 0 := by
      apply MvPolynomial.not_mem_support_iff.mp
      intro hm
      apply h
      have hh := (MvPolynomial.le_totalDegree hm).trans hp
      rw [Finsupp.sum_fintype (asFinsupp (exponentOfBox b)) (fun _ n => n) (by simp)] at hh
      simpa [degree] using hh
    rw [hc]
    simp only [polynomialBox, MvPolynomial.sum_def, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro m hm
    split
    · rename_i hh
      have hne : ballEmbedding 2 ⟨(m : Exponent 3),hh⟩ ≠ b := by
        intro he
        have hsame : (m : Exponent 3) = exponentOfBox b := by
          funext j
          exact congrArg (fun z => (z j).val) he
        exact h (hsame ▸ hh)
      simp [Pi.single_apply, Ne.symm hne]
    · rfl

theorem manuscriptGridMetric_objective :
    energy manuscriptGridMetric (polynomialBox 2 equilateralPolynomial) =
      (1-1/10^12)*(3*(alpha+1))^2 + (1/10^12)/4 * (3*alpha^2+12) := by
  rw [manuscriptGridMetric, energy_mix, extendGram_energy, polynomialBox_restrict,
    manuscriptGridBase_objective, diagonalMetric_energy]
  simp_rw [manuscriptGrid_polynomialBox_apply equilateralPolynomial
    (quadraticPolynomial_totalDegree_le _)]
  change (1-1/10^12)*(3*(alpha+1))^2 + (1/10^12) *
    (∑ b : Fin 3 → Fin 3, (1/2 : ℝ)^degree (exponentOfBox b) *
      ‖equilateralPolynomial.coeff (asFinsupp (exponentOfBox b))‖^2) = _
  rw [manuscriptGrid_diagonal_objective_aux]
  ring

private theorem manuscriptGridMetric_input_energy :
    energy manuscriptGridMetric (Pi.single (ballEmbedding 2 (constantIndex 3 2)) 1) = 1 :=
  mix_unit manuscriptGridBase_feasible _ _

/-- The printed metric is feasible and realizes the printed objective on a unit input. -/
theorem manuscript_exact_grid_witness :
    let r : ℝ := 1/2^19
    let T := wrappedTuple manuscriptGridMetric_psd (((r : ℝ) : ℂ)^3)
      manuscriptGridMetric_contractive
    let x := metricMk manuscriptGridMetric_psd (Pi.single (ballEmbedding 2 (constantIndex 3 2)) 1)
    IsGridTuple 3 r T ∧ ‖x‖ = 1 ∧
      ‖evaluate equilateralPolynomial T x‖^2 =
        (1-1/10^12)*(3*(alpha+1))^2 + (1/10^12)/4 * (3*alpha^2+12) := by
  classical
  dsimp only
  refine ⟨wrappedTuple_isGrid manuscriptGridMetric_psd _ (by norm_num)
    manuscriptGridMetric_contractive, ?_, ?_⟩
  · have h := (metricMk_norm_sq manuscriptGridMetric_psd
      (Pi.single (ballEmbedding 2 (constantIndex 3 2)) 1)).trans manuscriptGridMetric_input_energy
    nlinarith [norm_nonneg (metricMk manuscriptGridMetric_psd
      (Pi.single (ballEmbedding 2 (constantIndex 3 2)) 1))]
  · rw [evaluate_wrappedTuple manuscriptGridMetric_psd _ manuscriptGridMetric_contractive
      equilateralPolynomial (quadraticPolynomial_totalDegree_le _), metricMk_norm_sq,
      manuscriptGridMetric_objective]

end Tridisk.FiniteMoments.Grid
