import Tridisk.Foundations.RealGramDuality
import Tridisk.Foundations.BidiskInequality

/-! Nonnegative diagonal weights of total mass equal to the norm of a
binary quadratic. Used for the unshifted pinned slice majorant. -/

namespace Tridisk.MixedDegree

open scoped ENNReal Matrix
open Matrix

private theorem diagonalCertificate_eval_re_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (hz : (repeatedDiagonal w - quadraticBlock A).PosSemidef)
    (z : Fin n → ℂ) :
    (MvPolynomial.eval z (quadraticPolynomial A)).re ≤ ∑ i, w i * ‖z i‖ ^ 2 := by
  classical
  let x : RealGramIndex n → ℝ := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  let K := Matrix.vecMulVec x x
  have hK : realGram (fun (i : Fin n) (_ : Unit) => z i) = K := by
    ext (i | i) (j | j) <;>
      simp [K, x, realGram, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply] <;> rfl
  have htrace (B : Matrix (RealGramIndex n) (RealGramIndex n) ℝ) :
      Matrix.trace (B * K) = dotProduct x (B *ᵥ x) := by
    simp only [K, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he := hz.2 x
  rw [star_trivial, ← htrace, Matrix.sub_mul, Matrix.trace_sub] at he
  have hd : Matrix.trace (repeatedDiagonal w * K) = ∑ i, w i * ‖z i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, repeatedDiagonal, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, K, Matrix.vecMulVec_apply, x,
      ← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hscore := realGramScore_eq_re_pairing A (fun (i : Fin n) (_ : Unit) => z i)
  rw [realGramScore_eq_trace A (realGram_posSemidef _).isHermitian, hK] at hscore
  rw [hd,hscore] at he
  simpa only [sub_nonneg, eval_quadraticPolynomial, quadraticPairing, Fintype.sum_unique] using he

/-- For a binary quadratic, the unit-circle maximum of its dehomogenization
is also the minimum possible sum of the two weights in a global majorant. -/
theorem quadraticSlice_exists_weights (d b a : ℂ) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖d + b*z + a*z^2‖ ≤ S) :
    ∃ l : ℝ, ‖a‖ ≤ l ∧ l ≤ S - ‖d‖ ∧
      ∀ u v : ℂ, ‖d*u^2 + b*u*v + a*v^2‖ ≤ (S-l)*‖u‖^2 + l*‖v‖^2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![d,b/2;b/2,a]
  have hA (i j : Fin 2) : A i j = A j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have hEval (z : Fin 2 → ℂ) : MvPolynomial.eval z (quadraticPolynomial A) =
      d * z 0 ^ 2 + b * z 0 * z 1 + a * z 1 ^ 2 := by
    rw [eval_quadraticPolynomial]
    simp [A, Fin.sum_univ_two]
    <;> ring
  obtain ⟨w, hw, hwCert, hn, _⟩ := exists_minimal_quadraticGram_dual A hA
  have hs : w 0 + w 1 ≤ S := by
    apply (ENNReal.ofReal_le_ofReal_iff hS).1
    rw [← Fin.sum_univ_two w, ← hn, schurAglerNorm_eq_polydiskNorm_bidisk,
      polydiskNorm_eq_torusNorm]
    refine iSup_le fun z : Torus 2 => ENNReal.ofReal_le_ofReal ?_
    rw [hEval]
    have hne : z.val 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property 0]; norm_num)
    rw [show d*z.val 0^2+b*z.val 0*z.val 1+a*z.val 1^2 =
      z.val 0^2*(d+b*(z.val 1/z.val 0)+a*(z.val 1/z.val 0)^2) by field_simp [hne] <;> ring,
      norm_mul, norm_pow, z.property 0, one_pow, one_mul]
    exact h _ (by rw [norm_div, z.property 1, z.property 0, div_one])
  have hglobal (u v : ℂ) : ‖d*u^2 + b*u*v + a*v^2‖ ≤ w 0*‖u‖^2 + w 1*‖v‖^2 := by
    obtain ⟨r, hr, hr'⟩ := exists_square_phase (d*u^2 + b*u*v + a*v^2)
    have hR := diagonalCertificate_eval_re_le A w hwCert ![r*u,r*v]
    rw [hEval, Fin.sum_univ_two] at hR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, hr, one_mul] at hR
    rwa [show d*(r*u)^2+b*(r*u)*(r*v)+a*(r*v)^2 =
      r^2*(d*u^2+b*u*v+a*v^2) by ring, hr'] at hR
  have ha : ‖a‖ ≤ w 1 := by simpa using hglobal 0 1
  have hd : ‖d‖ ≤ w 0 := by simpa using hglobal 1 0
  refine ⟨w 1, ha, by linarith, fun u v => (hglobal u v).trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖)) _

end Tridisk.MixedDegree
