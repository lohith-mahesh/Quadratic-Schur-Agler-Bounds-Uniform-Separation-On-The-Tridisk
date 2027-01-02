import Tridisk.MixedDegree.SymmetricConstantPairing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The attaining Gram columns for the mean/variance envelope (4.8). -/

namespace Tridisk

open scoped ENNReal BigOperators

private theorem symmetricConstant_pairing_eq_sum {n : ℕ} {ι : Type} [Fintype ι]
    (A : Fin n → Fin n → ℂ) (u : Fin n → ι → ℂ) :
    quadraticPairing A u = ∑ k, MvPolynomial.eval (fun i => u i k) (quadraticPolynomial A) := by
  simp only [quadraticPairing, eval_quadraticPolynomial, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]

private theorem exists_squared_phase (b : ℂ) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ e^2*b = (‖b‖ : ℂ) := by
  by_cases hb : b = 0
  · exact ⟨1, norm_one, by simp [hb]⟩
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b‖ : ℂ) / b) zero_lt_two
  have hn : ‖e‖^2 = 1 := by
    rw [← norm_pow, he, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg b), div_self (norm_ne_zero_iff.mpr hb)]
  exact ⟨e, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn),
    by rw [he, div_mul_cancel₀ _ hb]⟩

/-- At each radius and circle point in (4.8), a finite Gram pairing attains
the binary value plus the full variance contribution. The mean is supported
on the auxiliary column's axis and the equilateral deviations are orthogonal
to it. The two squared phases align the two terms, even if one is zero. -/
theorem symmetricConstant_free_lower (Q : Polynomial 4) (c L H K : ℂ)
    (hQ : ∃ A : Fin 4 → Fin 4 → ℂ, Q = quadraticPolynomial A)
    (hEval : ∀ z : Fin 4 → ℂ,
      let μ := (z 1 + z 2 + z 3) / 3
      MvPolynomial.eval z Q =
        c * (z 0)^2 + L * z 0 * μ + H * μ^2 + K * ((z 1^2 + z 2^2 + z 3^2) / 3 - μ^2))
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ENNReal.ofReal (‖c + L * (t : ℂ) * ζ + H * (t : ℂ)^2 * ζ^2‖ +
      ‖K‖ * (1 - t^2)) ≤ schurAglerNorm Q := by
  obtain ⟨A, rfl⟩ := hQ
  rw [schurAglerNorm_quadraticPolynomial]
  let B := c + L * (t : ℂ) * ζ + H * (t : ℂ)^2 * ζ^2
  obtain ⟨d, hd, hdB⟩ := exists_squared_phase B
  obtain ⟨e, he, heK⟩ := exists_squared_phase K
  have ht2 : 0 ≤ 1 - t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1 + t by positivity)]
  let r := Real.sqrt ((1 - t^2) / 6)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (1 - t^2) / 6 := Real.sq_sqrt (by positivity)
  let μ : ℂ := d * (t : ℂ) * ζ
  let v : ℂ := e * (r : ℂ)
  let u : Fin 4 → Fin 4 → ℂ :=
    ![![d, 0, 0, 0], ![μ, 2*v, -v, -v], ![μ, -v, 2*v, -v], ![μ, -v, -v, 2*v]]
  have hμ : ‖μ‖ = t := by
    simp [μ, norm_mul, hd, hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hv : ‖v‖ = r := by
    simp [v, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hv2 : ‖2*v‖ = 2*r := by
    rw [norm_mul, hv]
    norm_num
  have hu (i : Fin 4) : ∑ k, ‖u i k‖^2 ≤ 1 := by
    fin_cases i <;>
      simp [u, Fin.sum_univ_four, hd, hμ, hv, hv2, norm_neg] <;>
      nlinarith only [hr2]
  have hp : quadraticPairing A u = d^2*B + 6*v^2*K := by
    rw [symmetricConstant_pairing_eq_sum, Fin.sum_univ_four]
    simp only [hEval]
    simp [u]
    dsimp [μ, B]
    ring
  have hkv : 6*v^2*K = (‖K‖ * (1 - t^2) : ℝ) := by
    have hr2c : (r : ℂ)^2 = (1 - (t : ℂ)^2) / 6 := by
      exact_mod_cast hr2
    calc
      6*v^2*K = 6*(r : ℂ)^2*(e^2*K) := by dsimp [v]; ring
      _ = _ := by rw [hr2c, heK]; push_cast; ring
  have hnonneg : 0 ≤ ‖B‖ + ‖K‖*(1-t^2) := by positivity
  have hnorm : ‖quadraticPairing A u‖ = ‖B‖ + ‖K‖*(1-t^2) := by
    rw [hp, hdB, hkv, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
  rw [← show ‖quadraticPairing A u‖ = _ from hnorm]
  exact quadraticPairing_le_pairingNorm A u hu


/-- The value of the binary-plus-variance envelope at a fixed radius and phase. -/
noncomputable def symmetricConstantEnvelopeValue (c L H K : ℂ) (t : ℝ) (ζ : ℂ) : ℝ :=
  ‖c + L * (t : ℂ) * ζ + H * (t : ℂ)^2 * ζ^2‖ + ‖K‖ * (1 - t^2)

/-- The binary-plus-variance supremum in (4.8), as an extended nonnegative real. -/
noncomputable def symmetricConstantEnvelope (c L H K : ℂ) : ℝ≥0∞ :=
  sSup {x | ∃ (t : ℝ) (ζ : ℂ), 0 ≤ t ∧ t ≤ 1 ∧ ‖ζ‖ = 1 ∧
    x = ENNReal.ofReal (symmetricConstantEnvelopeValue c L H K t ζ)}

/-- Exact equality with the envelope in (4.8). -/
theorem symmetricConstant_free_eq_envelope (Q : Polynomial 4) (c L H K : ℂ)
    (hQ : ∃ A : Fin 4 → Fin 4 → ℂ, Q = quadraticPolynomial A)
    (hEval : ∀ z : Fin 4 → ℂ,
      let μ := (z 1 + z 2 + z 3) / 3
      MvPolynomial.eval z Q =
        c * (z 0)^2 + L * z 0 * μ + H * μ^2 + K * ((z 1^2 + z 2^2 + z 3^2) / 3 - μ^2)) :
    schurAglerNorm Q = symmetricConstantEnvelope c L H K := by
  have hlow : symmetricConstantEnvelope c L H K ≤ schurAglerNorm Q := by
    apply sSup_le
    rintro _ ⟨t, ζ, ht, ht', hζ, rfl⟩
    exact symmetricConstant_free_lower Q c L H K hQ hEval t ht ht' ζ hζ
  let E := symmetricConstantEnvelope c L H K
  have hfinite : E ≠ ⊤ := (hlow.trans_lt (schurAglerNorm_lt_top Q)).ne
  have hf : ENNReal.ofReal E.toReal = E := ENNReal.ofReal_toReal hfinite
  apply le_antisymm _ hlow
  change schurAglerNorm Q ≤ E
  rw [← hf]
  refine symmetricConstant_free_upper Q c L H K E.toReal ENNReal.toReal_nonneg hQ hEval ?_
  intro t ht ht' ζ hζ
  change symmetricConstantEnvelopeValue c L H K t ζ ≤ E.toReal
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [hf]
  exact le_sSup ⟨t, ζ, ht, ht', hζ, rfl⟩


/-- The envelope is attained on the compact radius–phase product. -/
theorem symmetricConstantEnvelopeValue_attains (c L H K : ℂ) :
    ∃ (t : ℝ) (ζ : ℂ), 0 ≤ t ∧ t ≤ 1 ∧ ‖ζ‖ = 1 ∧
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ η : ℂ, ‖η‖ = 1 →
        symmetricConstantEnvelopeValue c L H K s η ≤
          symmetricConstantEnvelopeValue c L H K t ζ := by
  let D : Set (ℝ × ℂ) := (Set.Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℝ := fun a => symmetricConstantEnvelopeValue c L H K a.1 a.2
  have hcomp : IsCompact D :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod (isCompact_sphere (0 : ℂ) 1)
  have hne : D.Nonempty := by
    exact ⟨(0, 1), Set.mem_prod.mpr ⟨⟨le_rfl, zero_le_one⟩, by
      apply Metric.mem_sphere.mpr
      rw [dist_zero_right, norm_one]⟩⟩
  have hcont : Continuous f := by
    have h₁ : Continuous (fun a : ℝ × ℂ => (a.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have h₂ : Continuous (fun a : ℝ × ℂ => a.2) := continuous_snd
    unfold f symmetricConstantEnvelopeValue
    exact ((((continuous_const.add ((continuous_const.mul h₁).mul h₂)).add
      ((continuous_const.mul (h₁.pow 2)).mul (h₂.pow 2))).norm).add
      (continuous_const.mul (continuous_const.sub (continuous_fst.pow 2))))
  obtain ⟨⟨t, ζ⟩, hD, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hD' := Set.mem_prod.mp hD
  have hζ : ‖ζ‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hD'.2
  refine ⟨t, ζ, hD'.1.1, hD'.1.2, hζ, ?_⟩
  intro s hs hs' η hη
  apply (isMaxOn_iff.mp hmax) (s, η)
  exact Set.mem_prod.mpr ⟨⟨hs, hs'⟩, Metric.mem_sphere.mpr (by simpa only [dist_zero_right])⟩

/-- Equation (4.8) with an explicitly attained envelope value. -/
theorem symmetricConstant_free_eq_maximum (Q : Polynomial 4) (c L H K : ℂ)
    (hQ : ∃ A : Fin 4 → Fin 4 → ℂ, Q = quadraticPolynomial A)
    (hEval : ∀ z : Fin 4 → ℂ,
      let μ := (z 1 + z 2 + z 3) / 3
      MvPolynomial.eval z Q =
        c * (z 0)^2 + L * z 0 * μ + H * μ^2 + K * ((z 1^2 + z 2^2 + z 3^2) / 3 - μ^2)) :
    ∃ (t : ℝ) (ζ : ℂ), 0 ≤ t ∧ t ≤ 1 ∧ ‖ζ‖ = 1 ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ η : ℂ, ‖η‖ = 1 →
        symmetricConstantEnvelopeValue c L H K s η ≤
          symmetricConstantEnvelopeValue c L H K t ζ) ∧
      schurAglerNorm Q = ENNReal.ofReal (symmetricConstantEnvelopeValue c L H K t ζ) := by
  obtain ⟨t, ζ, ht, ht', hζ, hmax⟩ := symmetricConstantEnvelopeValue_attains c L H K
  have ht2 : 0 ≤ 1 - t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1 + t by positivity)]
  have hnonneg : 0 ≤ symmetricConstantEnvelopeValue c L H K t ζ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ht2)
  have hupper := symmetricConstant_free_upper Q c L H K
    (symmetricConstantEnvelopeValue c L H K t ζ) hnonneg hQ hEval hmax
  have hlower := symmetricConstant_free_lower Q c L H K hQ hEval t ht ht' ζ hζ
  exact ⟨t, ζ, ht, ht', hζ, hmax, le_antisymm hupper hlower⟩

end Tridisk

