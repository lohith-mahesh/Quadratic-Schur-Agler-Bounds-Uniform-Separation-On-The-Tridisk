import Tridisk.FiniteMoments.GridSDPMatrix

/-! # Gaussian-rational data in the wrapped optimization problem -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators

/-- Both rectangular coordinates are rational. -/
def GaussianRational (z : ℂ) : Prop :=
  ∃ a b : ℚ, z.re = a ∧ z.im = b

theorem GaussianRational.ofRat (q : ℚ) : GaussianRational (q : ℂ) :=
  ⟨q, 0, by simp, by simp⟩

theorem GaussianRational.zero : GaussianRational (0 : ℂ) := by
  simpa using GaussianRational.ofRat 0

theorem GaussianRational.one : GaussianRational (1 : ℂ) := by
  simpa using GaussianRational.ofRat 1

theorem GaussianRational.add {x y : ℂ} (hx : GaussianRational x) (hy : GaussianRational y) :
    GaussianRational (x+y) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  exact ⟨a+c,b+d,by simp [ha,hc],by simp [hb,hd]⟩

theorem GaussianRational.mul {x y : ℂ} (hx : GaussianRational x) (hy : GaussianRational y) :
    GaussianRational (x*y) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  exact ⟨a*c-b*d,a*d+b*c,by simp [Complex.mul_re,ha,hb,hc,hd],
    by simp [Complex.mul_im,ha,hb,hc,hd]⟩

variable {m : ℕ} [NeZero m]

private def PreservesRational (S : Module.End ℂ (Box m → ℂ)) : Prop :=
  ∀ x, (∀ b, GaussianRational (x b)) → ∀ b, GaussianRational (S x b)

private theorem preservesRational_mul {S T : Module.End ℂ (Box m → ℂ)}
    (hS : PreservesRational S) (hT : PreservesRational T) : PreservesRational (S*T) :=
  fun x hx => hS (T x) (hT x hx)

private theorem preservesRational_pow {S : Module.End ℂ (Box m → ℂ)}
    (hS : PreservesRational S) (n : ℕ) : PreservesRational (S^n) := by
  induction n with
  | zero => simpa [PreservesRational]
  | succ n ih => rw [pow_succ]; exact preservesRational_mul ih hS

private theorem preservesRational_prod (S : List (Module.End ℂ (Box m → ℂ)))
    (hS : ∀ A ∈ S, PreservesRational A) : PreservesRational S.prod := by
  induction S with
  | nil => simpa [PreservesRational]
  | cons A S ih =>
    simp only [List.prod_cons]
    exact preservesRational_mul (hS A (by simp)) (ih (fun B hB => hS B (by simp [hB])))

private theorem wrap_preservesRational (w : ℚ) (i : Fin 3) :
    PreservesRational (wrap (m := m) (w : ℂ) i) := by
  intro x hx b
  change GaussianRational ((if b i = 0 then (w : ℂ) else 1) * x (previous i b))
  split
  · exact (GaussianRational.ofRat w).mul (hx _)
  · exact GaussianRational.one.mul (hx _)

/-- The SDP objective vector, calculated directly in the wrapped basis.
Unlike point-evaluation at complex grid roots, this uses only the rational
parameter \(r^m\) and exact coefficient products. -/
noncomputable def wrappedObjective (w : ℂ) (p : Polynomial 3) : Box m → ℂ :=
  p.sum fun e c => c • (List.ofFn fun i : Fin 3 => wrap w i ^ e i).prod boxUnit

private theorem boxUnit_rational (b : Box m) : GaussianRational (boxUnit b) := by
  classical
  by_cases h : b = 0
  · subst b
    simpa [boxUnit] using GaussianRational.one
  · simpa [boxUnit, Pi.single_apply, h] using GaussianRational.zero

theorem wrappedObjective_rational (w : ℚ) (p : Polynomial 3)
    (hp : ∀ a, GaussianRational (MvPolynomial.coeff a p)) (b : Box m) :
    GaussianRational (wrappedObjective (w : ℂ) p b) := by
  classical
  simp only [wrappedObjective, MvPolynomial.sum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have sum_rat (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → ℂ)
      (hf : ∀ e ∈ S, GaussianRational (f e)) : GaussianRational (∑ e ∈ S, f e) := by
    induction S using Finset.induction_on with
    | empty => simpa using GaussianRational.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (by simp)).add (ih (fun e he => hf e (by simp [he])))
  apply sum_rat
  intro a _
  apply (hp a).mul
  apply preservesRational_prod _ ?_ boxUnit boxUnit_rational b
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact preservesRational_pow (wrap_preservesRational w i) _

theorem gridVandermonde_wrappedObjective (r : ℝ) (p : Polynomial 3) :
    gridVandermonde (m := m) r (wrappedObjective ((r : ℂ)^m) p) = gridValue r p := by
  classical
  let V := gridVandermonde (m := m) r
  have hVunit : V boxUnit = 1 := by
    funext χ
    rw [show V boxUnit χ = gridVandermonde r boxUnit χ from rfl, gridVandermonde_apply]
    simp [boxUnit, Pi.single_apply]
  have hpow (i : Fin 3) (n : ℕ) (x : Box m → ℂ) :
      V ((wrap ((r : ℂ)^m) i ^ n) x) = (diagonalOperator r i ^ n) (V x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (wrap ((r : ℂ)^m) i), pow_succ' (diagonalOperator r i),
        Module.End.mul_apply, Module.End.mul_apply, gridVandermonde_intertwines, ih]
  have hword (s : List (Fin 3 × ℕ)) (x : Box m → ℂ) :
      V ((s.map fun e => wrap ((r : ℂ)^m) e.1 ^ e.2).prod x) =
        (s.map fun e => diagonalOperator r e.1 ^ e.2).prod (V x) := by
    induction s with
    | nil => rfl
    | cons e s ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, hpow, ih]
  funext χ
  simp only [wrappedObjective, MvPolynomial.sum_def, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, gridValue, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  let s := List.ofFn fun i : Fin 3 => (i, e i)
  have he := congrFun (hword s boxUnit) χ
  simp only [s, hVunit, List.map_ofFn, Function.comp_def] at he
  change MvPolynomial.coeff e p * V ((List.ofFn fun i => wrap ((r : ℂ)^m) i ^ e i).prod boxUnit) χ = _
  rw [he]
  congr 1
  have hd (s : List (Fin 3 × ℕ)) (x : Box m → ℂ) :
      (s.map fun e => diagonalOperator r e.1 ^ e.2).prod x χ =
        (s.map fun e => gridEigenvalue r (χ e.1)^e.2).prod * x χ := by
    induction s with
    | nil => simp
    | cons e s ih =>
      simp [List.map_cons, List.prod_cons, Module.End.mul_apply, diagonalOperator_pow_apply, ih,
        mul_assoc]
  have h := hd s 1
  simpa only [s, List.map_ofFn, Function.comp_def, Pi.one_apply, mul_one, List.prod_ofFn] using h

theorem wrappedObjective_is_SDP_vector (r : ℝ) (hr : r ≠ 0) (p : Polynomial 3) :
    wrappedObjective (m := m) ((r : ℂ)^m) p = (gridCoordEquiv r hr).symm (gridValue r p) := by
  apply (gridCoordEquiv r hr).injective
  rw [LinearEquiv.apply_symm_apply]
  exact gridVandermonde_wrappedObjective r p

end Tridisk.FiniteMoments.Grid
