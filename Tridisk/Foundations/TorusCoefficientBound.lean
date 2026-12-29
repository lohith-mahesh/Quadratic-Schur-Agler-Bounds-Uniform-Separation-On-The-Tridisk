import Tridisk.Foundations.TorusMaximum
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite Fourier averaging on a product of roots-of-unity grids recovers each
coefficient. The grid has more points in each coordinate than the degree. -/

namespace Tridisk

open scoped ENNReal

private theorem sum_primitive_powers {N a b : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (ha : a < N) (hb : b < N) :
    (∑ j : Fin N, ζ ^ ((j : ℕ) * (a + (N - b)))) = if a = b then (N : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    have he : a + (N - a) = N := by omega
    simp [he, pow_mul, Nat.mul_comm _ N, hζ.pow_eq_one]
  · rw [if_neg h]
    have hp : ζ ^ (a + (N - b)) ≠ 1 := by
      intro hh
      obtain ⟨k, hk⟩ := (hζ.pow_eq_one_iff_dvd _).mp hh
      have h0 : 0 < a + (N - b) := by omega
      have h2 : a + (N - b) < N * 2 := by omega
      have hk1 : 0 < k := by
        by_contra! hk0
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hk2 : k < 2 := by
        by_contra! hk2
        have := Nat.mul_le_mul_left N hk2
        omega
      have : k = 1 := by omega
      simp [this] at hk
      omega
    have hpn : (ζ ^ (a + (N - b))) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm (a + (N - b)) N, pow_mul, hζ.pow_eq_one, one_pow]
    simp only [Nat.mul_comm (_ : ℕ) (a + (N - b)), pow_mul]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hp, hpn, sub_self, zero_div]

theorem coefficient_norm_le_of_torus_bound {d : ℕ} (p : Polynomial d)
    (a : Fin d →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hpB : ∀ z : Torus d, ‖MvPolynomial.eval z.val p‖ ≤ B) :
    ‖p.coeff a‖ ≤ B := by
  classical
  by_cases has : a ∈ p.support
  swap
  · simp [MvPolynomial.not_mem_support_iff.mp has, hB]
  let N := p.totalDegree + 1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hz : ‖ζ‖ = 1 := hζ.norm'_eq_one hN
  have hbnd (m : Fin d →₀ ℕ) (hm : m ∈ p.support) (i : Fin d) : m i < N := by
    have hdeg := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
    have hterm : m i ≤ ∑ j : Fin d, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    omega
  let grid (k : Fin d → Fin N) : Torus d :=
    ⟨fun i => ζ ^ (k i : ℕ), fun i => by simp [norm_pow, hz]⟩
  let weight (k : Fin d → Fin N) : ℂ :=
    ∏ i : Fin d, ζ ^ ((k i : ℕ) * (N - a i))
  have hw (k : Fin d → Fin N) : ‖weight k‖ = 1 := by
    simp [weight, norm_prod, norm_pow, hz]
  have horth (m : Fin d →₀ ℕ) (hm : m ∈ p.support) :
      (∑ k : Fin d → Fin N, ∏ i : Fin d, ζ ^ ((k i : ℕ) * (m i + (N - a i)))) =
        if m = a then (N : ℂ) ^ d else 0 := by
    rw [← Fintype.piFinset_univ,
      Finset.sum_prod_piFinset (g := fun i (j : Fin N) => ζ ^ ((j : ℕ) * (m i + (N - a i))))]
    simp only [sum_primitive_powers hζ (hbnd m hm _) (hbnd a has _)]
    split_ifs with he
    · subst m
      simp
    · have hh : ∃ i, m i ≠ a i := by
        by_contra hn
        apply he
        apply Finsupp.ext
        intro i
        by_contra hi
        exact hn ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hfourier :
      (∑ k : Fin d → Fin N, MvPolynomial.eval (grid k).val p * weight k) =
        (N : ℂ) ^ d * p.coeff a := by
    simp only [MvPolynomial.eval_eq', grid, weight, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ m ∈ p.support, p.coeff m *
          (∑ k : Fin d → Fin N, ∏ i : Fin d, ζ ^ ((k i : ℕ) * (m i + (N - a i)))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_add, Nat.mul_add]
      _ = _ := by
        rw [Finset.sum_congr rfl (fun m hm => congrArg (p.coeff m * ·) (horth m hm))]
        simp [Finset.sum_ite_eq', has, mul_comm]
  have hsum :
      ‖∑ k : Fin d → Fin N, MvPolynomial.eval (grid k).val p * weight k‖ ≤
      (N : ℝ) ^ d * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d → Fin N, B :=
        Finset.sum_le_sum (fun k _ => by simpa [norm_mul, hw] using hpB (grid k))
      _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul]
  rw [hfourier, norm_mul, norm_pow, Complex.norm_natCast] at hsum
  exact le_of_mul_le_mul_left hsum (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _)

/-- Each coefficient is bounded by the scalar torus norm, in every degree. -/
theorem coefficient_norm_le_torusNorm {d : ℕ} (p : Polynomial d) (a : Fin d →₀ ℕ) :
    ENNReal.ofReal ‖p.coeff a‖ ≤ torusNorm p := by
  obtain ⟨z, hz⟩ := exists_torus_norming_point p
  rw [hz]
  refine ENNReal.ofReal_le_ofReal (coefficient_norm_le_of_torus_bound p a (norm_nonneg _) ?_)
  intro w
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [← hz]
  exact le_iSup (fun w : Torus d => ENNReal.ofReal ‖MvPolynomial.eval w.val p‖) w

theorem coefficient_norm_le_torusNorm_toReal {d : ℕ} (p : Polynomial d)
    (a : Fin d →₀ ℕ) : ‖p.coeff a‖ ≤ (torusNorm p).toReal := by
  simpa using ENNReal.toReal_mono (torusNorm_lt_top p).ne
    (coefficient_norm_le_torusNorm p a)

end Tridisk
