import Tridisk.FiniteMoments.GridExtension
import Tridisk.FiniteMoments.GridContraction
import Tridisk.FiniteMoments.GridOrbit
import Tridisk.FiniteMoments.FejerApproximation

/-! # Quantitative approximation by a fixed-radius spectral grid -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators ENNReal ComplexOrder

variable {d : ℕ}

private def gridMonomialWord (m : Fin d →₀ ℕ) : List (Fin d) :=
  (List.ofFn fun i => List.replicate (m i) i).flatten

private theorem wordExponent_gridMonomialWord (m : Fin d →₀ ℕ) :
    wordExponent (gridMonomialWord m) = m := by
  funext j
  simp only [wordExponent, gridMonomialWord, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, List.map_replicate, List.sum_replicate,
    List.sum_ofFn, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, coordinate]
  simp [coordinate, mul_ite, eq_comm]

private theorem length_gridMonomialWord (m : Fin d →₀ ℕ) :
    (gridMonomialWord m).length = degree (m : Exponent d) := by
  rw [← wordExponent_gridMonomialWord m, degree_wordExponent]

private theorem prod_gridMonomialWord {M : Type*} [Monoid M] (a : Fin d → M)
    (m : Fin d →₀ ℕ) :
    ((gridMonomialWord m).map a).prod = (List.ofFn fun i => a i ^ m i).prod := by
  simp [gridMonomialWord, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def]

private theorem gridMonomialWord_length_le_totalDegree {p : Polynomial d} {m : Fin d →₀ ℕ}
    (hm : m ∈ p.support) : (gridMonomialWord m).length ≤ p.totalDegree := by
  rw [length_gridMonomialWord, degree, ← Finsupp.sum_fintype m (fun _ n => n) (by simp)]
  exact MvPolynomial.le_totalDegree hm

private theorem wrappedTuple_word_mk {m : ℕ} [NeZero m]
    {G : Matrix (Box m) (Box m) ℂ} (hG : G.PosSemidef) (w : ℂ)
    (h : ∀ i x, energy G (wrap w i x) ≤ energy G x)
    (s : List (Fin 3)) (x : Box m → ℂ) :
    (s.map (wrappedTuple hG w h).operator).prod (metricMk hG x) =
      metricMk hG ((s.map (wrap w)).prod x) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply,
      Module.End.mul_apply, ih]
    exact metricOperator_mk hG _ _ _

private theorem wrap_word_ball {N : ℕ} (w : ℂ) (s : List (Fin 3)) (hs : s.length ≤ N) :
    ((s.map (wrap w)).prod) (Pi.single (ballEmbedding N (constantIndex 3 N)) 1) =
      Pi.single (ballEmbedding N ⟨wordExponent s, by simpa using hs⟩) 1 := by
  classical
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih (by simpa using (Nat.le_of_succ_le hs))]
    apply wrap_single_ball
    simp [wordExponent, add_comm]

private noncomputable def polynomialBox (N : ℕ) (p : Polynomial 3) : Box (N+1) → ℂ :=
  p.sum fun m c =>
    if hm : degree (m : Exponent 3) ≤ N then Pi.single (ballEmbedding N ⟨m, hm⟩) c else 0

private theorem polynomialBox_restrict (N : ℕ) (p : Polynomial 3) :
    polynomialBox N p ∘ ballEmbedding N = polynomialVector N p := by
  classical
  funext b
  rw [Function.comp_apply, polynomialVector_apply]
  let m := Finsupp.equivFunOnFinite.symm b.val
  have hm : (m : Exponent 3) = b.val := Finsupp.equivFunOnFinite.apply_symm_apply b.val
  simp only [polynomialBox, MvPolynomial.sum_def, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · have h : degree (m : Exponent 3) ≤ N := hm ▸ b.property
    have hb : (⟨(m : Exponent 3), h⟩ : DegreeBall 3 N) = b := Subtype.ext hm
    rw [dif_pos h, hb, Pi.single_eq_same]
  · intro c _ hcm
    by_cases h : degree (c : Exponent 3) ≤ N
    · have hcb : (⟨(c : Exponent 3), h⟩ : DegreeBall 3 N) ≠ b := fun e =>
        hcm (Finsupp.ext (congrFun ((congrArg Subtype.val e).trans hm.symm)))
      simp [h, Pi.single_apply, (ballEmbedding N).injective.eq_iff, hcb, Ne.symm hcb]
    · simp [h]
  · intro h
    simp [MvPolynomial.not_mem_support_iff.mp h]

private theorem evaluate_wrappedTuple {N : ℕ} {G : Matrix (Box (N+1)) (Box (N+1)) ℂ}
    (hG : G.PosSemidef) (w : ℂ) (h : ∀ i x, energy G (wrap w i x) ≤ energy G x)
    (p : Polynomial 3) (hp : p.totalDegree ≤ N) :
    evaluate p (wrappedTuple hG w h)
      (metricMk hG (Pi.single (ballEmbedding N (constantIndex 3 N)) 1)) =
      metricMk hG (polynomialBox N p) := by
  classical
  unfold evaluate polynomialBox
  simp only [MvPolynomial.sum_def, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := (gridMonomialWord_length_le_totalDegree hm).trans hp
  rw [← prod_gridMonomialWord, wrappedTuple_word_mk, wrap_word_ball w _ hd, ← map_smul]
  have hd' : degree (m : Exponent 3) ≤ N := length_gridMonomialWord m ▸ hd
  rw [dif_pos hd']
  congr 1
  rw [show (⟨wordExponent (gridMonomialWord m), by simpa using hd⟩ : DegreeBall 3 N) =
    ⟨m, hd'⟩ from Subtype.ext (wordExponent_gridMonomialWord m)]
  ext b
  by_cases hh : b = ballEmbedding N ⟨m, hd'⟩ <;>
    simp [Pi.single_apply, hh, eq_comm]

private theorem energy_single {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (i : ι) :
    energy G (Pi.single i 1) = (G i i).re := by
  simp [energy, form, ← Pi.single_star, Matrix.mulVec_single_one,
    single_one_dotProduct]

private theorem mix_unit {N : ℕ} {G : Gram 3 N} (hG : IsFeasibleGram G)
    (a η : ℝ) :
    energy (mix a η (extendGram G)) (Pi.single (ballEmbedding N (constantIndex 3 N)) 1) = 1 := by
  classical
  let c := constantIndex 3 N
  let b := ballEmbedding N c
  let x : Box (N+1) → ℂ := Pi.single b 1
  have hx : x ∘ ballEmbedding N = (Pi.single c 1 : DegreeBall 3 N → ℂ) := by
    funext j
    simp [x, b, Function.comp_apply, Pi.single_apply, (ballEmbedding N).injective.eq_iff]
  have hg : gramEnergy G (Pi.single c 1) = 1 := by
    change energy G (Pi.single c 1) = 1
    rw [energy_single, show G c c = 1 from hG.unitConstant]
    rfl
  have hb : total b = 0 := by simp [b, c, total, ballEmbedding, constantIndex]
  have hd : energy (diagonalMetric a) x = 1 := by
    rw [diagonalMetric_energy]
    rw [Finset.sum_eq_single b]
    · simp [x, diagonalWeight, hb]
    · intro j hj hne
      simp [x, Pi.single_apply, hne]
    · simp
  change energy (mix a η (extendGram G)) x = 1
  rw [energy_mix, extendGram_energy, hx, hg, hd]
  ring

/-- Quantitative lower bound for the contraction norm on the prescribed grid,
together with domination by the Schur–Agler norm (Proposition 9.1). -/
theorem quantitative_spectral_grid (N : ℕ) (hN : 2 ≤ N) (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hη : 256 * ((N+1 : ℕ) : ℝ)^4 * r^(N+1) < 1) :
    ENNReal.ofReal (Real.sqrt
      (1-256*((N+1 : ℕ) : ℝ)^4*r^(N+1))) * finiteCoefficientTest N p ≤
        spectralGridNorm (N+1) r p ∧ spectralGridNorm (N+1) r p ≤ schurAglerNorm p := by
  classical
  let m := N+1
  let a : ℝ := 1 - 1/(m : ℝ)
  let w : ℝ := r^m
  let η : ℝ := 256*(m : ℝ)^4*w
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := pow_le_one₀ hr₀.le hr₁.le
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have ha : 0 ≤ a := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact sub_nonneg.mpr ((div_le_iff₀ (show (0 : ℝ) < m by linarith)).mpr
      (by simpa only [one_mul] using hmR))
  refine ⟨?_, spectralGridNorm_le _ _ _⟩
  change ENNReal.ofReal (Real.sqrt (1-η)) * finiteCoefficientTest N p ≤ spectralGridNorm m r p
  rw [finiteCoefficientTest, ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨G, hG⟩
  let M := mix a η (extendGram G)
  have hM : M.PosSemidef := mix_psd _ _ _ (extendGram_psd hG.posSemidef) ha hη₀ hη.le
  have hMc (i : Fin 3) (x : Box m → ℂ) :
      energy M (wrap ((r : ℂ)^m) i x) ≤ energy M x := by
    rw [← Complex.ofReal_pow]
    exact mixed_wrap_contractive hm w hw₀ hw₁ hη.le _ (extendGram_entry_le hG)
      (extendGram_unwrapped G hG) i x
  let T := wrappedTuple hM ((r : ℂ)^m) hMc
  let x := metricMk hM (Pi.single (ballEmbedding N (constantIndex 3 N)) 1)
  have hx : ‖x‖ = 1 := by
    have hx' : ‖x‖^2 = 1 := (metricMk_norm_sq hM _).trans (mix_unit hG a η)
    nlinarith [norm_nonneg x]
  have ho : ‖evaluate p T x‖ ≤ ‖evaluate p T‖ := by
    simpa only [hx, mul_one] using (evaluate p T).le_opNorm x
  have hy : ‖evaluate p T x‖ ^ 2 =
      energy M (polynomialBox N p) := by
    rw [show evaluate p T x = metricMk hM (polynomialBox N p) from
      evaluate_wrappedTuple hM _ hMc p (hp.trans hN), metricMk_norm_sq]
  have hsq : (1-η) * gramEnergy G (polynomialVector N p) ≤ ‖evaluate p T x‖ ^ 2 := by
    rw [hy]
    dsimp only [M]
    rw [energy_mix, extendGram_energy, polynomialBox_restrict]
    have hz := energy_nonneg (diagonalMetric_psd a ha) (polynomialBox N p)
    linarith [mul_nonneg hη₀ hz]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply le_trans ?_ (evaluation_le_spectralGridNorm p m r T (wrappedTuple_isGrid hM r hr₀ hMc))
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ho
  rw [← Real.sqrt_mul (sub_nonneg.mpr hη.le)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

end Tridisk.FiniteMoments.Grid
