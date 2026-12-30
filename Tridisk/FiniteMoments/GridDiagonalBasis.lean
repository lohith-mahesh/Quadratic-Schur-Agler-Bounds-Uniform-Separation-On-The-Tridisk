import Tridisk.FiniteMoments.GridCyclicPowers
import Tridisk.FiniteMoments.GridSpectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Vandermonde

/-! # The diagonal and wrapped-monomial coordinates of a spectral grid -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators

variable {m : ℕ} [NeZero m]

noncomputable def gridEigenvalue (r : ℝ) (j : Fin m) : ℂ :=
  (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / m) ^ (j : ℕ)

theorem gridEigenvalue_pow (r : ℝ) (j : Fin m) :
    (gridEigenvalue r j)^m = (r : ℂ)^m := by
  unfold gridEigenvalue
  rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) m, pow_mul,
    (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).pow_eq_one, one_pow, mul_one]

theorem gridEigenvalue_injective {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (gridEigenvalue (m := m) r) := by
  intro i j hij
  apply Fin.ext
  exact (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) hij)

/-- Enumerate all the eigenvalues of the radius-r m-grid once. -/
noncomputable def gridEigenvalueEquiv (r : ℝ) (hr : r ≠ 0) :
    Fin m ≃ {μ : ℂ // μ^m = (r : ℂ)^m} :=
  Equiv.ofBijective (fun j => ⟨gridEigenvalue r j, gridEigenvalue_pow r j⟩) ⟨
    fun _ _ h => gridEigenvalue_injective hr (congrArg Subtype.val h),
    fun μ => by
      obtain ⟨ζ, hz, hμ⟩ := (rootOfScaledUnity_iff hr μ.val).mp μ.property
      obtain ⟨j, hj, hjz⟩ := (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).eq_pow_of_pow_eq_one hz
      exact ⟨⟨j, hj⟩, Subtype.ext (by simpa only [gridEigenvalue, Fin.val_mk, hjz] using hμ.symm)⟩⟩

/-- Coordinate multiplication in the joint diagonal basis. -/
noncomputable def diagonalOperator (r : ℝ) (i : Fin 3) :
    Module.End ℂ (Box m → ℂ) where
  toFun x χ := gridEigenvalue r (χ i) * x χ
  map_add' _ _ := by ext χ; apply mul_add
  map_smul' _ _ := by ext χ; simp [mul_left_comm]

omit [NeZero m] in
theorem diagonalOperator_pow_apply (r : ℝ) (i : Fin 3) (n : ℕ) (x : Box m → ℂ) (χ : Box m) :
    (diagonalOperator r i ^ n) x χ = gridEigenvalue r (χ i) ^ n * x χ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply]
    change gridEigenvalue r (χ i) * ((diagonalOperator r i ^ n) x χ) = _
    rw [ih, mul_assoc]

theorem diagonalOperator_pow (r : ℝ) (i : Fin 3) :
    diagonalOperator (m := m) r i ^ m = ((r : ℂ)^m) • 1 := by
  apply LinearMap.ext
  intro x
  funext χ
  rw [diagonalOperator_pow_apply, gridEigenvalue_pow]
  rfl

omit [NeZero m] in
theorem diagonalOperator_commute (r : ℝ) (i j : Fin 3) :
    Commute (diagonalOperator (m := m) r i) (diagonalOperator r j) := by
  apply LinearMap.ext
  intro x
  funext χ
  change gridEigenvalue r (χ i) * (gridEigenvalue r (χ j) * x χ) =
    gridEigenvalue r (χ j) * (gridEigenvalue r (χ i) * x χ)
  exact mul_left_comm ..

/-- Evaluate the wrapped monomial coordinates on every spectral grid point. -/
noncomputable def gridVandermonde (r : ℝ) : Module.End ℂ (Box m → ℂ) :=
  Matrix.mulVecLin (fun χ a => ∏ j, gridEigenvalue r (χ j) ^ (a j : ℕ))

omit [NeZero m] in
theorem gridVandermonde_apply (r : ℝ) (x : Box m → ℂ) (χ : Box m) :
    gridVandermonde r x χ = ∑ a, (∏ j, gridEigenvalue r (χ j) ^ (a j : ℕ)) * x a := rfl

theorem gridVandermonde_injective {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (gridVandermonde (m := m) r) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h_all (i j k : Fin m) :
      ∑ a : Fin m, gridEigenvalue r i ^ (a : ℕ) *
        (∑ b : Fin m, gridEigenvalue r j ^ (b : ℕ) *
          (∑ c : Fin m, gridEigenvalue r k ^ (c : ℕ) * x ![a,b,c])) = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp hx) ![i,j,k]
    rw [gridVandermonde_apply] at h
    simp only [Fin.prod_univ_three] at h
    simp_rw [Finset.mul_sum]
    have he (q : Box m → ℂ) :
        ∑ f, q f = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, q ![a,b,c] := by
      let e : Box m ≃ (Fin m × Fin m × Fin m) :=
        { toFun := fun f => (f 0, f 1, f 2)
          invFun := fun x => ![x.1,x.2.1,x.2.2]
          left_inv := by intro f; funext i; fin_cases i <;> rfl
          right_inv := by rintro ⟨a,b,c⟩; rfl }
      calc
        _ = ∑ x : Fin m × Fin m × Fin m, q (e.symm x) :=
          Fintype.sum_equiv e _ _ (fun f => by rw [Equiv.symm_apply_apply])
        _ = _ := by simp [Fintype.sum_prod_type, e]
    rw [he] at h
    simpa [mul_assoc] using h
  have h_first (j k a : Fin m) :
      ∑ b : Fin m, gridEigenvalue r j ^ (b : ℕ) *
        (∑ c : Fin m, gridEigenvalue r k ^ (c : ℕ) * x ![a,b,c]) = 0 :=
    congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (gridEigenvalue_injective hr)
      (fun i => h_all i j k)) a
  have h_second (k a b : Fin m) :
      ∑ c : Fin m, gridEigenvalue r k ^ (c : ℕ) * x ![a,b,c] = 0 :=
    congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (gridEigenvalue_injective hr)
      (fun j => h_first j k a)) b
  have h_last (a b c : Fin m) : x ![a,b,c] = 0 :=
    congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (gridEigenvalue_injective hr)
      (fun k => h_second k a b)) c
  funext b
  have h : ![b 0,b 1,b 2] = b := by funext i; fin_cases i <;> rfl
  simpa only [h] using h_last (b 0) (b 1) (b 2)

noncomputable def gridCoordEquiv (r : ℝ) (hr : r ≠ 0) :
    (Box m → ℂ) ≃ₗ[ℂ] (Box m → ℂ) :=
  LinearEquiv.ofInjectiveEndo (gridVandermonde r) (gridVandermonde_injective hr)

private theorem moment_kernel_wrap (r : ℝ) (i : Fin 3) (χ b : Box m) :
    (∏ j, gridEigenvalue r (χ j) ^ (b j : ℕ)) *
      (if b i = 0 then (r : ℂ)^m else 1) =
    gridEigenvalue r (χ i) *
      (∏ j, gridEigenvalue r (χ j) ^ (previous i b j : ℕ)) := by
  classical
  cases m with
  | zero => exact (b i).elim0
  | succ n =>
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have he : (∏ j ∈ (Finset.univ.erase i), gridEigenvalue r (χ j) ^ (previous i b j : ℕ)) =
        ∏ j ∈ (Finset.univ.erase i), gridEigenvalue r (χ j) ^ (b j : ℕ) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [previous, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he, mul_left_comm, mul_assoc]
    congr 1
    rw [← pow_succ', show previous i b i = b i - 1 by simp [previous], Fin.coe_sub_one]
    by_cases h : b i = 0
    · simp [h, gridEigenvalue_pow]
    · simp only [h, if_false, mul_one]
      have hh : (b i).val ≠ 0 := fun hz => h (Fin.ext hz)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hh)]

/-- The weighted wrapped shifts and diagonal coordinate multiplications are
the same operators in the two bases. -/
theorem gridVandermonde_intertwines (r : ℝ) (i : Fin 3) (x : Box m → ℂ) :
    gridVandermonde r (wrap ((r : ℂ)^m) i x) =
      diagonalOperator r i (gridVandermonde r x) := by
  funext χ
  change gridVandermonde r (wrap ((r : ℂ)^m) i x) χ =
    gridEigenvalue r (χ i) * gridVandermonde r x χ
  rw [gridVandermonde_apply, gridVandermonde_apply, Finset.mul_sum]
  let F (a : Box m) := gridEigenvalue r (χ i) *
    ((∏ j, gridEigenvalue r (χ j) ^ (a j : ℕ)) * x a)
  rw [← Fintype.sum_equiv (previous i) (F ∘ previous i) F (by simp)]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ j, gridEigenvalue r (χ j) ^ (b j : ℕ)) *
      ((if b i = 0 then (r : ℂ)^m else 1) * x (previous i b)) =
    F (previous i b)
  rw [← mul_assoc, moment_kernel_wrap, mul_assoc]

end Tridisk.FiniteMoments.Grid
