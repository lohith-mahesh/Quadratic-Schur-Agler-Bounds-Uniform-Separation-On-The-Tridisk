import Tridisk.FiniteMoments.GridDiagonal

/-! # Powers of the wrapped shifts and their scalar similarity -/

namespace Tridisk.FiniteMoments.Grid

variable {m : ℕ} [NeZero m]

private theorem wrapOne_pow_apply (i : Fin 3) (n : ℕ) (x : Box m → ℂ) (b : Box m) :
    ((wrap 1 i)^n) x b = x (Function.update b i (b i - (n : Fin m))) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if b i = 0 then (1 : ℂ) else 1) * ((wrap 1 i)^n) x (previous i b) = _
    simp only [ite_self, one_mul, ih, previous, Equiv.coe_fn_mk, Function.update_self,
      Function.update_idem, Nat.cast_succ, sub_sub, add_comm (1 : Fin m)]

theorem wrapOne_pow (i : Fin 3) :
    wrap (m := m) 1 i ^ m = 1 := by
  apply LinearMap.ext
  intro x
  funext b
  simp [wrapOne_pow_apply]

private theorem total_previous_zero (i : Fin 3) (b : Box m) (h : b i = 0) :
    total (previous i b) + 1 = total b + m := by
  cases m with
  | zero => exact (b i).elim0
  | succ n =>
    classical
    have hval : (previous i b i).val = n := by simp [previous, Fin.coe_sub_one, h]
    rw [total, total, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hval, h]
    simp only [Fin.val_zero, add_zero]
    rw [add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [previous, Function.update_of_ne (Finset.mem_erase.mp hj).1]

private def diagonalScale (r : ℂ) : (Box m → ℂ) →ₗ[ℂ] (Box m → ℂ) where
  toFun x b := r ^ total b * x b
  map_add' _ _ := by ext; apply mul_add
  map_smul' c x := by ext; simp [mul_left_comm]

omit [NeZero m] in
private theorem diagonalScale_injective {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (diagonalScale (m := m) r) := by
  intro x y h
  ext b
  apply mul_left_cancel₀ (pow_ne_zero (total b) hr)
  exact congrFun h b

private theorem diagonalScale_wrap (r : ℂ) (i : Fin 3) (x : Box m → ℂ) :
    diagonalScale r (wrap (r ^ m) i x) = r • wrap 1 i (diagonalScale r x) := by
  ext b
  change r ^ total b * ((if b i = 0 then r ^ m else 1) * x (previous i b)) =
    r * ((if b i = 0 then (1 : ℂ) else 1) * (r ^ total (previous i b) * x (previous i b)))
  by_cases h : b i = 0
  · simp only [h, if_true, one_mul, ← mul_assoc, ← pow_add]
    rw [← total_previous_zero i b h, add_comm, pow_add, pow_one]
  · simp only [h, if_false, one_mul, ← mul_assoc, ← pow_add]
    rw [← total_previous i b h, add_comm, pow_add, pow_one]

private theorem diagonalScale_wrap_pow (r : ℂ) (i : Fin 3) (x : Box m → ℂ) (n : ℕ) :
    diagonalScale r ((wrap (r ^ m) i ^ n) x) =
      r ^ n • (wrap 1 i ^ n) (diagonalScale r x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (wrap (r^m) i), pow_succ' (wrap 1 i), Module.End.mul_apply,
      diagonalScale_wrap, ih, map_smul, smul_smul, ← pow_succ']
    rfl

theorem wrap_pow {r : ℂ} (hr : r ≠ 0) (i : Fin 3) :
    wrap (r ^ m) i ^ m = (r ^ m) • (1 : Module.End ℂ (Box m → ℂ)) := by
  apply LinearMap.ext
  intro x
  apply diagonalScale_injective hr
  simp [diagonalScale_wrap_pow, wrapOne_pow]

end Tridisk.FiniteMoments.Grid
