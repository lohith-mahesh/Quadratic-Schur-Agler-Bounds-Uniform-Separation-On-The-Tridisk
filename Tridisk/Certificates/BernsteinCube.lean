import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact Bernstein certificates for integer polynomials of coordinate degree at most four.
The midpoint matrices are scaled by 16, so every comparison uses integers. -/

namespace Tridisk.Certificates.BernsteinCube

open scoped BigOperators

abbrev Line := Fin 5 → ℤ
abbrev Cube := Fin 5 → Fin 5 → Fin 5 → ℤ

def chooseFour : Fin 5 → ℝ := ![1, 4, 6, 4, 1]

noncomputable def basis (x : ℝ) (i : Fin 5) : ℝ :=
  chooseFour i * x ^ (i : ℕ) * (1 - x) ^ (4 - (i : ℕ))

noncomputable def lineValue (a : Line) (x : ℝ) : ℝ := ∑ i, (a i : ℝ) * basis x i

noncomputable def value (a : Cube) (x y z : ℝ) : ℝ :=
  ∑ i, (∑ j, (∑ k, (a i j k : ℝ) * basis z k) * basis y j) * basis x i

noncomputable def powerValue (a : Cube) (x y z : ℝ) : ℝ :=
  ∑ i, (∑ j, (∑ k, (a i j k : ℝ) * z ^ (k : ℕ)) * y ^ (j : ℕ)) * x ^ (i : ℕ)

def powerToLine (a : Line) : Line := ![
  12 * a 0,
  12 * a 0 + 3 * a 1,
  12 * a 0 + 6 * a 1 + 2 * a 2,
  12 * a 0 + 9 * a 1 + 6 * a 2 + 3 * a 3,
  12 * (a 0 + a 1 + a 2 + a 3 + a 4)]

def leftLine (a : Line) : Line := ![
  16 * a 0,
  8 * (a 0 + a 1),
  4 * (a 0 + 2 * a 1 + a 2),
  2 * (a 0 + 3 * a 1 + 3 * a 2 + a 3),
  a 0 + 4 * a 1 + 6 * a 2 + 4 * a 3 + a 4]

def rightLine (a : Line) : Line := ![
  a 0 + 4 * a 1 + 6 * a 2 + 4 * a 3 + a 4,
  2 * (a 1 + 3 * a 2 + 3 * a 3 + a 4),
  4 * (a 2 + 2 * a 3 + a 4),
  8 * (a 3 + a 4),
  16 * a 4]

theorem lineValue_powerToLine (a : Line) (x : ℝ) :
    lineValue (powerToLine a) x = 12 * ∑ i : Fin 5, (a i : ℝ) * x ^ (i : ℕ) := by
  simp [lineValue, basis, chooseFour, powerToLine, Fin.sum_univ_succ]
  ring

theorem lineValue_leftLine (a : Line) (x : ℝ) :
    lineValue (leftLine a) x = 16 * lineValue a (x / 2) := by
  simp [lineValue, basis, chooseFour, leftLine, Fin.sum_univ_succ]
  ring

theorem lineValue_rightLine (a : Line) (x : ℝ) :
    lineValue (rightLine a) x = 16 * lineValue a ((x + 1) / 2) := by
  simp [lineValue, basis, chooseFour, rightLine, Fin.sum_univ_succ]
  ring

def transformX (f : Line → Line) (a : Cube) : Cube := fun i j k => f (fun i' => a i' j k) i
def transformY (f : Line → Line) (a : Cube) : Cube := fun i j k => f (fun j' => a i j' k) j
def transformZ (f : Line → Line) (a : Cube) : Cube := fun i j k => f (a i j) k

/-- Dense coefficients are materialized once per conversion or split. -/
structure Dense where
  table : Vector (Vector (Vector ℤ 5) 5) 5

def Dense.ofCube (a : Cube) : Dense :=
  ⟨Vector.ofFn (fun i => Vector.ofFn fun j => Vector.ofFn (a i j))⟩

def Dense.toCube (a : Dense) : Cube := fun i j k => ((a.table.get i).get j).get k

@[simp] theorem Dense.toCube_ofCube (a : Cube) : (Dense.ofCube a).toCube = a := by
  funext i j k
  simp [Dense.toCube, Dense.ofCube, Vector.get, Array.getElem_ofFn]

def coefficientTable (a : Cube) : Dense :=
  let a₀ := Dense.ofCube a
  let az := Dense.ofCube (transformZ powerToLine a₀.toCube)
  let ay := Dense.ofCube (transformY powerToLine az.toCube)
  Dense.ofCube (transformX powerToLine ay.toCube)

def coefficients (a : Cube) : Cube := (coefficientTable a).toCube

noncomputable def tensor (a : Cube) (u v w : Fin 5 → ℝ) : ℝ :=
  ∑ i, (∑ j, (∑ k, (a i j k : ℝ) * w k) * v j) * u i

private theorem tensor_swapYZ (a : Cube) (u v w : Fin 5 → ℝ) :
    tensor (fun i j k => a i k j) u v w = tensor a u w v := by
  unfold tensor
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u i) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem tensor_swapXZ (a : Cube) (u v w : Fin 5 → ℝ) :
    tensor (fun i j k => a k j i) u v w = tensor a w v u := by
  unfold tensor
  simp only [Finset.sum_mul]
  calc
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, (a k j i : ℝ) * w k * v j * u i)
        = ∑ j : Fin 5, ∑ i : Fin 5, ∑ k : Fin 5, (a k j i : ℝ) * w k * v j * u i :=
          Finset.sum_comm
    _ = ∑ j : Fin 5, ∑ k : Fin 5, ∑ i : Fin 5, (a k j i : ℝ) * w k * v j * u i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5, (a k j i : ℝ) * w k * v j * u i :=
          Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring

private theorem tensor_transformZ (f : Line → Line) (a : Cube) (u v w w' : Fin 5 → ℝ) (c : ℝ)
    (h : ∀ l : Line, (∑ k, (f l k : ℝ) * w k) = c * ∑ k, (l k : ℝ) * w' k) :
    tensor (transformZ f a) u v w = c * tensor a u v w' := by
  simp only [tensor, transformZ, h]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_assoc, ← Finset.mul_sum]

private theorem tensor_transformY (f : Line → Line) (a : Cube) (u v v' w : Fin 5 → ℝ) (c : ℝ)
    (h : ∀ l : Line, (∑ k, (f l k : ℝ) * v k) = c * ∑ k, (l k : ℝ) * v' k) :
    tensor (transformY f a) u v w = c * tensor a u v' w := by
  rw [← tensor_swapYZ (transformY f a) u w v]
  change tensor (transformZ f (fun i j k => a i k j)) u w v = _
  rw [tensor_transformZ _ _ _ _ _ _ _ h, tensor_swapYZ]

private theorem tensor_transformX (f : Line → Line) (a : Cube) (u u' v w : Fin 5 → ℝ) (c : ℝ)
    (h : ∀ l : Line, (∑ k, (f l k : ℝ) * u k) = c * ∑ k, (l k : ℝ) * u' k) :
    tensor (transformX f a) u v w = c * tensor a u' v w := by
  rw [← tensor_swapXZ (transformX f a) w v u]
  change tensor (transformZ f (fun i j k => a k j i)) w v u = _
  rw [tensor_transformZ _ _ _ _ _ _ _ h, tensor_swapXZ]

theorem value_coefficients (a : Cube) (x y z : ℝ) :
    value (coefficients a) x y z = 1728 * powerValue a x y z := by
  change tensor (coefficients a) (basis x) (basis y) (basis z) =
    1728 * tensor a (fun i => x ^ (i : ℕ)) (fun j => y ^ (j : ℕ)) (fun k => z ^ (k : ℕ))
  simp only [coefficients, coefficientTable, Dense.toCube_ofCube]
  rw [tensor_transformX _ _ _ _ _ _ _ (fun l => lineValue_powerToLine l x),
    tensor_transformY _ _ _ _ _ _ _ (fun l => lineValue_powerToLine l y),
    tensor_transformZ _ _ _ _ _ _ _ (fun l => lineValue_powerToLine l z)]
  ring

inductive Axis where
  | first | second | third

def Axis.next : Axis → Axis
  | .first => .second
  | .second => .third
  | .third => .first

def Axis.transform (axis : Axis) : (Line → Line) → Cube → Cube :=
  match axis with
  | .first => transformX
  | .second => transformY
  | .third => transformZ

noncomputable def Axis.coordinate (axis : Axis) (x y z : ℝ) : ℝ :=
  match axis with
  | .first => x
  | .second => y
  | .third => z

noncomputable def Axis.update (axis : Axis) (a : Cube) (t x y z : ℝ) : ℝ :=
  match axis with
  | .first => value a t y z
  | .second => value a x t z
  | .third => value a x y t

theorem axis_transform (axis : Axis) (f : Line → Line) (a : Cube) (x y z t c : ℝ)
    (h : ∀ l, lineValue (f l) (axis.coordinate x y z) = c * lineValue l t) :
    value (axis.transform f a) x y z = c * axis.update a t x y z := by
  cases axis with
  | first => exact tensor_transformX _ _ _ _ _ _ _ h
  | second => exact tensor_transformY _ _ _ _ _ _ _ h
  | third => exact tensor_transformZ _ _ _ _ _ _ _ h

def positive (a : Cube) : Bool :=
  (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
    (List.finRange 5).all (fun k => decide (0 < a i j k))))

theorem basis_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (i : Fin 5) :
    0 ≤ basis x i := by
  have hc : 0 ≤ chooseFour i := by fin_cases i <;> norm_num [chooseFour]
  exact mul_nonneg (mul_nonneg hc (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem value_nonneg_of_positive {a : Cube} (ha : positive a = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ value a x y z := by
  have hcoef (i j k : Fin 5) : 0 ≤ (a i j k : ℝ) := by
    have h : 0 < a i j k := by
      unfold positive at ha
      exact of_decide_eq_true
        ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ha) i
          (List.mem_finRange i))) j (List.mem_finRange j))) k (List.mem_finRange k))
    exact_mod_cast h.le
  unfold value
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (hcoef i j k) (basis_nonneg hz k))
        (basis_nonneg hy j)) (basis_nonneg hx i)

theorem value_nonneg_of_split (axis : Axis) (a : Cube)
    (hL : ∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      z ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ value (axis.transform leftLine a) x y z)
    (hR : ∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      z ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ value (axis.transform rightLine a) x y z)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ value a x y z := by
  rcases hx with ⟨hx₀, hx₁⟩
  rcases hy with ⟨hy₀, hy₁⟩
  rcases hz with ⟨hz₀, hz₁⟩
  cases axis with
  | first =>
    by_cases hs : x ≤ 1 / 2
    · have h := hL (2 * x) y z ⟨by linarith, by linarith⟩ ⟨hy₀, hy₁⟩ ⟨hz₀, hz₁⟩
      rw [axis_transform .first _ _ _ _ _ x 16 (fun l => by
        convert lineValue_leftLine l (2 * x) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
    · have h := hR (2 * x - 1) y z ⟨by linarith, by linarith⟩ ⟨hy₀, hy₁⟩ ⟨hz₀, hz₁⟩
      rw [axis_transform .first _ _ _ _ _ x 16 (fun l => by
        convert lineValue_rightLine l (2 * x - 1) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
  | second =>
    by_cases hs : y ≤ 1 / 2
    · have h := hL x (2 * y) z ⟨hx₀, hx₁⟩ ⟨by linarith, by linarith⟩ ⟨hz₀, hz₁⟩
      rw [axis_transform .second _ _ _ _ _ y 16 (fun l => by
        convert lineValue_leftLine l (2 * y) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
    · have h := hR x (2 * y - 1) z ⟨hx₀, hx₁⟩ ⟨by linarith, by linarith⟩ ⟨hz₀, hz₁⟩
      rw [axis_transform .second _ _ _ _ _ y 16 (fun l => by
        convert lineValue_rightLine l (2 * y - 1) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
  | third =>
    by_cases hs : z ≤ 1 / 2
    · have h := hL x y (2 * z) ⟨hx₀, hx₁⟩ ⟨hy₀, hy₁⟩ ⟨by linarith, by linarith⟩
      rw [axis_transform .third _ _ _ _ _ z 16 (fun l => by
        convert lineValue_leftLine l (2 * z) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
    · have h := hR x y (2 * z - 1) ⟨hx₀, hx₁⟩ ⟨hy₀, hy₁⟩ ⟨by linarith, by linarith⟩
      rw [axis_transform .third _ _ _ _ _ z 16 (fun l => by
        convert lineValue_rightLine l (2 * z - 1) using 2 ; simp [Axis.coordinate])] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)

def check : ℕ → Axis → Dense → Bool
  | 0, _, a => positive a.toCube
  | n+1, i, a => positive a.toCube ||
      (check n i.next (Dense.ofCube (i.transform leftLine a.toCube)) &&
        check n i.next (Dense.ofCube (i.transform rightLine a.toCube)))

theorem sound {n : ℕ} {i : Axis} {a : Dense} (h : check n i a = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ value a.toCube x y z := by
  induction n generalizing i a x y z with
  | zero => exact value_nonneg_of_positive h hx hy hz
  | succ n ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hL, hR⟩
    · exact value_nonneg_of_positive h hx hy hz
    · exact value_nonneg_of_split i a.toCube
        (fun x y z hx hy hz => by simpa only [Dense.toCube_ofCube] using ih hL hx hy hz)
        (fun x y z hx hy hz => by simpa only [Dense.toCube_ofCube] using ih hR hx hy hz)
        hx hy hz

end Tridisk.Certificates.BernsteinCube
