import Tridisk.UniformQuotient.LeafLabels
import Tridisk.UniformQuotient.ScalarMatrixBounds

/-! Formal terms track their originating signed leaf labels before collecting
equal exponent vectors. -/

namespace Tridisk.Ray

noncomputable section

open scoped BigOperators

structure LabelledTerm (n : ℕ) where
  amplitude : ℂ
  labels : Leaf n → ℤ

abbrev TermSeries (n : ℕ) := List (LabelledTerm n)

def LabelledTerm.scale {n : ℕ} (a : ℂ) (t : LabelledTerm n) : LabelledTerm n :=
  ⟨a * t.amplitude, t.labels⟩

def LabelledTerm.multiply {n : ℕ} (a b : LabelledTerm n) : LabelledTerm n :=
  ⟨a.amplitude * b.amplitude, a.labels + b.labels⟩

def LabelledTerm.flip {n : ℕ} (a : LabelledTerm n) : LabelledTerm n :=
  ⟨star a.amplitude, -a.labels⟩

def LabelledTerm.eval {n : ℕ} (z : Coordinate → ℂ) (t : LabelledTerm n) : ℂ :=
  t.amplitude * ∏ j, z j ^ labelledExponent t.labels j

def labelledExponent_add {n : ℕ} (a b : Leaf n → ℤ) (j : Coordinate) :
    labelledExponent (a+b) j = labelledExponent a j + labelledExponent b j := by
  simp [labelledExponent, add_mul, Finset.sum_add_distrib]

def labelledExponent_neg {n : ℕ} (a : Leaf n → ℤ) (j : Coordinate) :
    labelledExponent (-a) j = -labelledExponent a j := by
  simp [labelledExponent]

theorem LabelledTerm.eval_scale {n : ℕ} (z : Coordinate → ℂ) (c : ℂ) (t : LabelledTerm n) :
    (t.scale c).eval z = c * t.eval z := by
  simp [LabelledTerm.eval, LabelledTerm.scale, mul_assoc]

theorem LabelledTerm.eval_multiply {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, z i ≠ 0)
    (a b : LabelledTerm n) : (a.multiply b).eval z = a.eval z * b.eval z := by
  simp only [LabelledTerm.eval, LabelledTerm.multiply, labelledExponent_add]
  have h : (∏ j, z j ^ (labelledExponent a.labels j + labelledExponent b.labels j)) =
      (∏ j, z j ^ labelledExponent a.labels j) * ∏ j, z j ^ labelledExponent b.labels j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (hz j) _ _)
  rw [h]
  ring

theorem LabelledTerm.eval_flip {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (t : LabelledTerm n) : t.flip.eval z = star (t.eval z) := by
  have h (j : Coordinate) : star (z j) = (z j)⁻¹ := by
    rw [Complex.inv_def, ← Complex.sq_norm, hz, one_pow, inv_one, Complex.ofReal_one, mul_one]
    rfl
  simp only [LabelledTerm.eval, LabelledTerm.flip, labelledExponent_neg, Complex.star_def,
    map_mul, map_prod, map_zpow₀]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.star_def, h, inv_zpow]
  simp [zpow_neg]

def evalSeries {n : ℕ} (z : Coordinate → ℂ) (as : TermSeries n) : ℂ :=
  (as.map (LabelledTerm.eval z)).sum

def scaleSeries {n : ℕ} (c : ℂ) (as : TermSeries n) : TermSeries n :=
  as.map (LabelledTerm.scale c)

def multiplySeries {n : ℕ} (as bs : TermSeries n) : TermSeries n :=
  as.flatMap fun a => bs.map (LabelledTerm.multiply a)

def flipSeries {n : ℕ} (as : TermSeries n) : TermSeries n := as.map LabelledTerm.flip

@[simp] theorem evalSeries_append {n : ℕ} (z : Coordinate → ℂ) (as bs : TermSeries n) :
    evalSeries z (as ++ bs) = evalSeries z as + evalSeries z bs := by
  simp [evalSeries]

theorem evalSeries_scale {n : ℕ} (z : Coordinate → ℂ) (c : ℂ) (as : TermSeries n) :
    evalSeries z (scaleSeries c as) = c * evalSeries z as := by
  simp [evalSeries, scaleSeries, List.map_map, Function.comp_def, LabelledTerm.eval_scale,
    List.sum_map_mul_left]

theorem evalSeries_multiply {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, z i ≠ 0)
    (as bs : TermSeries n) :
    evalSeries z (multiplySeries as bs) = evalSeries z as * evalSeries z bs := by
  induction as with
  | nil => simp [multiplySeries, evalSeries]
  | cons a as ih =>
      rw [show multiplySeries (a :: as) bs =
          bs.map (LabelledTerm.multiply a) ++ multiplySeries as bs from rfl, evalSeries_append, ih]
      simp [evalSeries, List.map_map, Function.comp_def, LabelledTerm.eval_multiply hz,
        List.sum_map_mul_left, add_mul]

theorem evalSeries_flip {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, ‖z i‖ = 1) (as : TermSeries n) :
    evalSeries z (flipSeries as) = star (evalSeries z as) := by
  induction as with
  | nil => simp [flipSeries, evalSeries]
  | cons a as ih =>
      change a.flip.eval z + evalSeries z (flipSeries as) = star (a.eval z + evalSeries z as)
      rw [LabelledTerm.eval_flip hz, ih, star_add]

def termRow {n : ℕ} (r σ : ℝ) (ab : TermSeries n × TermSeries n) (f : TermSeries n) :
    TermSeries n × TermSeries n :=
  (scaleSeries r ab.1 ++ scaleSeries (-σ) (multiplySeries ab.2 (flipSeries f)),
    scaleSeries σ (multiplySeries ab.1 f) ++ scaleSeries r ab.2)

def initialTerms (n : ℕ) : TermSeries n × TermSeries n := ([⟨1,0⟩], [])

def combineChildren {n : ℕ} (r σ : ℝ) (fs : List (TermSeries n)) : TermSeries n :=
  (fs.foldl (termRow r σ) (initialTerms n)).2

private theorem evalSeries_termRow {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (r σ : ℝ) (ab : TermSeries n × TermSeries n) (f : TermSeries n) :
    (evalSeries z (termRow r σ ab f).1, evalSeries z (termRow r σ ab f).2) =
      matrixRow r σ (evalSeries z ab.1, evalSeries z ab.2) (evalSeries z f) := by
  have hz₀ (i : Coordinate) : z i ≠ 0 := fun hi => by have hzi := hz i; simp [hi] at hzi
  simp only [termRow, evalSeries_append, evalSeries_scale, evalSeries_multiply hz₀,
    evalSeries_flip hz, Complex.ofReal_neg, matrixRow]
  apply Prod.ext <;> ring

theorem evalSeries_combineChildren {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {r σ : ℝ} (hr : r ^ 2 + σ ^ 2 ≤ 1) (fs : List (TermSeries n))
    (hf : ∀ f ∈ fs, ‖evalSeries z f‖ ≤ 1) : ‖evalSeries z (combineChildren r σ fs)‖ ≤ 1 := by
  have h : ∀ ab : TermSeries n × TermSeries n,
      (evalSeries z (fs.foldl (termRow r σ) ab).1,
        evalSeries z (fs.foldl (termRow r σ) ab).2) =
      (fs.map (evalSeries z)).foldl (matrixRow r σ) (evalSeries z ab.1, evalSeries z ab.2) := by
    clear hf
    induction fs with
    | nil => intro ab; rfl
    | cons f fs ih =>
        intro ab
        simpa only [List.foldl_cons, List.map_cons, evalSeries_termRow hz] using ih (termRow r σ ab f)
  have h' := congrArg Prod.snd (h (initialTerms n))
  dsimp only at h'
  have e0 : evalSeries z (initialTerms n).1 = 1 := by
    simp [initialTerms, evalSeries, LabelledTerm.eval, labelledExponent]
  have e1 : evalSeries z (initialTerms n).2 = 0 := rfl
  rw [combineChildren, h', e0, e1]
  apply matrixProduct_entry_norm hr
  intro f hf'
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
  exact hf g hg

end

end Tridisk.Ray

