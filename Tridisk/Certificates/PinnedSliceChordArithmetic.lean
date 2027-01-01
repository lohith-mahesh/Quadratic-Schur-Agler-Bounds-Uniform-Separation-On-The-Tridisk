import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer upper bounds for the three chords between circumscribed polygon vertices.
The checked lattice uses truncation toward zero and adds three lattice units per
chord, accounting for both rounded endpoints. -/

namespace Tridisk.Certificates

/-- A planar lattice point in units of the common scale. -/
abbrev ChordLatticePoint := ℤ × ℤ

/-- The smallest natural integer whose square is at least `n`. -/
def chordCeilSqrt (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 < n then n.sqrt + 1 else n.sqrt

theorem le_chordCeilSqrt_sq (n : ℕ) : n ≤ chordCeilSqrt n ^ 2 := by
  unfold chordCeilSqrt
  split
  · exact (Nat.lt_succ_sqrt' n).le
  · omega

/-- Python's integer conversion on a rational number, i.e. truncation toward zero. -/
def chordTrunc (q : ℚ) : ℤ :=
  if 0 ≤ q then ⌊q⌋ else -⌊-q⌋

theorem chordTrunc_error (q : ℚ) : |(q : ℝ) - (chordTrunc q : ℝ)| ≤ 1 := by
  have hFloor (r : ℚ) : |(r : ℝ) - (⌊r⌋ : ℤ)| ≤ 1 := by
    apply abs_le.mpr
    have hlo := Int.floor_le (r : ℝ)
    have hhi := Int.lt_floor_add_one (r : ℝ)
    rw [Rat.floor_cast] at hlo hhi
    constructor <;> linarith only [hlo, hhi]
  unfold chordTrunc
  split
  · exact hFloor q
  · have h := hFloor (-q)
    push_cast at h ⊢
    rwa [show (q : ℝ) - -(⌊-q⌋ : ℤ) = -(-(q : ℝ) - (⌊-q⌋ : ℤ)) by ring,
      abs_neg]

/-- The exact rational vertex interpreted in the complex plane. -/
def chordRationalPoint (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

/-- A rational vertex rounded in scaled lattice units. -/
def chordRound (S : ℕ) (q : ℚ × ℚ) : ChordLatticePoint :=
  (chordTrunc ((S : ℚ) * q.1), chordTrunc ((S : ℚ) * q.2))

/-- Difference-chord bound in lattice units. -/
def chordLatticeMinus (a b : ChordLatticePoint) : ℕ :=
  chordCeilSqrt (((a.1-b.1)^2 + (a.2-b.2)^2 : ℤ).toNat) + 3

/-- Sum-chord bound in lattice units, for the chord to the antipodal vertex. -/
def chordLatticePlus (a b : ChordLatticePoint) : ℕ :=
  chordCeilSqrt (((a.1+b.1)^2 + (a.2+b.2)^2 : ℤ).toNat) + 3

private def chordLatticeComplex (a : ChordLatticePoint) : ℂ := ⟨a.1, a.2⟩

private theorem norm_error_le (z : ℂ) (hr : |z.re| ≤ 1) (hi : |z.im| ≤ 1) :
    ‖z‖ ≤ 3/2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hx := (sq_le_sq₀ (abs_nonneg z.re) zero_le_one).mpr hr
  have hy := (sq_le_sq₀ (abs_nonneg z.im) zero_le_one).mpr hi
  rw [sq_abs, one_pow] at hx hy
  nlinarith only [hx, hy]

private theorem scaled_round_norm_error_le (S : ℕ) (q : ℚ × ℚ) :
    ‖(S : ℝ) • chordRationalPoint q - chordLatticeComplex (chordRound S q)‖ ≤ 3/2 := by
  apply norm_error_le <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      sub_zero, chordRationalPoint, chordLatticeComplex, chordRound]
  · simpa only [Rat.cast_mul, Rat.cast_natCast] using
      chordTrunc_error ((S : ℚ) * q.1)
  · simpa only [Rat.cast_mul, Rat.cast_natCast] using
      chordTrunc_error ((S : ℚ) * q.2)

private theorem lattice_norm_le (x y : ℤ) :
    ‖(⟨x, y⟩ : ℂ)‖ ≤ chordCeilSqrt ((x^2 + y^2).toNat) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hInt : (0 : ℤ) ≤ x^2 + y^2 := by positivity
  have hCast := Int.toNat_of_nonneg hInt
  have hNat := le_chordCeilSqrt_sq ((x^2+y^2).toNat)
  have hR : (((x^2+y^2).toNat : ℕ) : ℝ) ≤
      (chordCeilSqrt ((x^2+y^2).toNat) : ℝ)^2 := by exact_mod_cast hNat
  have he : (((x^2+y^2).toNat : ℕ) : ℝ) = (x : ℝ)^2 + (y : ℝ)^2 := by
    exact_mod_cast hCast
  rw [he] at hR
  simpa only [pow_two] using hR

/-- Norm of a scaled exact difference chord, bounded by integer arithmetic. -/
theorem scaled_chord_minus_le (S : ℕ) (q r : ℚ × ℚ) :
    (S : ℝ) * ‖chordRationalPoint q - chordRationalPoint r‖ ≤
      (chordLatticeMinus (chordRound S q) (chordRound S r) : ℝ) := by
  let Q : ℂ := (S : ℝ) • chordRationalPoint q
  let R : ℂ := (S : ℝ) • chordRationalPoint r
  let a := chordRound S q
  let b := chordRound S r
  let A := chordLatticeComplex a
  let B := chordLatticeComplex b
  have hq : ‖Q-A‖ ≤ 3/2 := scaled_round_norm_error_le S q
  have hr : ‖R-B‖ ≤ 3/2 := scaled_round_norm_error_le S r
  have hAB : ‖A-B‖ ≤ chordCeilSqrt (((a.1-b.1)^2 + (a.2-b.2)^2 : ℤ).toNat) := by
    have h : A-B = ⟨(↑(a.1-b.1) : ℝ), (↑(a.2-b.2) : ℝ)⟩ := by
      apply Complex.ext <;> simp [A, B, chordLatticeComplex]
    rw [h]
    exact lattice_norm_le _ _
  have h := norm_add_le (A-B) ((Q-A)-(R-B))
  rw [show A-B+((Q-A)-(R-B)) = Q-R by ring] at h
  have hscale : ‖Q-R‖ = (S : ℝ) * ‖chordRationalPoint q - chordRationalPoint r‖ := by
    dsimp only [Q,R]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg S)]
  rw [← hscale, chordLatticeMinus, Nat.cast_add, Nat.cast_ofNat]
  exact h.trans (add_le_add hAB ((norm_sub_le _ _).trans (by linarith only [hq,hr])))

/-- Norm of a scaled exact sum chord, bounded by integer arithmetic. -/
theorem scaled_chord_plus_le (S : ℕ) (q r : ℚ × ℚ) :
    (S : ℝ) * ‖chordRationalPoint q + chordRationalPoint r‖ ≤
      (chordLatticePlus (chordRound S q) (chordRound S r) : ℝ) := by
  let Q : ℂ := (S : ℝ) • chordRationalPoint q
  let R : ℂ := (S : ℝ) • chordRationalPoint r
  let a := chordRound S q
  let b := chordRound S r
  let A := chordLatticeComplex a
  let B := chordLatticeComplex b
  have hq : ‖Q-A‖ ≤ 3/2 := scaled_round_norm_error_le S q
  have hr : ‖R-B‖ ≤ 3/2 := scaled_round_norm_error_le S r
  have hAB : ‖A+B‖ ≤ chordCeilSqrt (((a.1+b.1)^2 + (a.2+b.2)^2 : ℤ).toNat) := by
    have h : A+B = ⟨(↑(a.1+b.1) : ℝ), (↑(a.2+b.2) : ℝ)⟩ := by
      apply Complex.ext <;> simp [A, B, chordLatticeComplex]
    rw [h]
    exact lattice_norm_le _ _
  have h := norm_add_le (A+B) ((Q-A)+(R-B))
  rw [show A+B+((Q-A)+(R-B)) = Q+R by ring] at h
  have hscale : ‖Q+R‖ = (S : ℝ) * ‖chordRationalPoint q + chordRationalPoint r‖ := by
    dsimp only [Q,R]
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg S)]
  rw [← hscale, chordLatticePlus, Nat.cast_add, Nat.cast_ofNat]
  exact h.trans (add_le_add hAB ((norm_add_le _ _).trans (by linarith only [hq,hr])))

/-- The integer numerator at one ordered triple; the final denominator is twice
the common lattice scale. -/
def chordTripleUnits (a b c : ChordLatticePoint) : ℕ :=
  chordLatticeMinus a b + chordLatticeMinus b c + chordLatticePlus c a

private def chordFinMax {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldr (fun i v => Nat.max (f i) v) 0

private theorem le_chordFinMax {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    f i ≤ chordFinMax f := by
  have hList (l : List (Fin n)) (hi : i ∈ l) :
      f i ≤ l.foldr (fun j v => Nat.max (f j) v) 0 := by
    induction l with
    | nil => simp at hi
    | cons j t ih =>
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_max_left _ _
      · exact (ih hi).trans (le_max_right _ _)
  exact hList _ (List.mem_finRange i)

/-- An exact finite check of the worst ordered triple. -/
def chordTripleMaximum {n : ℕ} (points : Fin n → ChordLatticePoint) : ℕ :=
  chordFinMax fun i => chordFinMax fun j => chordFinMax fun k =>
    if i ≤ j ∧ j ≤ k then chordTripleUnits (points i) (points j) (points k) else 0

/-- A finite lattice maximum bounds the true half-perimeter of any ordered
triple of the exact rational vertices. -/
theorem half_chord_sum_le_chordTripleMaximum {n S : ℕ} (hS : 0 < S)
    (points : Fin n → ℚ × ℚ) {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (‖chordRationalPoint (points i) - chordRationalPoint (points j)‖ +
     ‖chordRationalPoint (points j) - chordRationalPoint (points k)‖ +
     ‖chordRationalPoint (points k) + chordRationalPoint (points i)‖)/2 ≤
       (chordTripleMaximum (chordRound S ∘ points) : ℝ)/(2*S) := by
  let p := chordRound S ∘ points
  have hmax : chordTripleUnits (p i) (p j) (p k) ≤ chordTripleMaximum p := by
    calc
      _ = (if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) := by
        rw [if_pos ⟨hij,hjk⟩]
      _ ≤ chordFinMax (fun k =>
          if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) :=
        le_chordFinMax (fun k =>
          if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) k
      _ ≤ chordFinMax (fun j => chordFinMax fun k =>
          if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) :=
        le_chordFinMax (fun j => chordFinMax fun k =>
          if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) j
      _ ≤ _ := le_chordFinMax (fun i => chordFinMax fun j => chordFinMax fun k =>
        if i ≤ j ∧ j ≤ k then chordTripleUnits (p i) (p j) (p k) else 0) i
  have hcast : (chordTripleUnits (p i) (p j) (p k) : ℝ) ≤
      (chordTripleMaximum p : ℝ) := by exact_mod_cast hmax
  simp only [chordTripleUnits, Nat.cast_add, p, Function.comp_apply] at hcast
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)*S)).mpr
  linarith only [scaled_chord_minus_le S (points i) (points j),
    scaled_chord_minus_le S (points j) (points k),
    scaled_chord_plus_le S (points k) (points i), hcast]

/-- The rounded square-root numerator used in the outer lens semiaxes.
The natural square root is computed on the floored scaled square; an
additional unit is needed exactly when its square falls below the rational. -/
def chordSqrtUpperNumerator (S : ℕ) (x : ℚ) : ℕ :=
  let y := x * (S : ℚ)^2
  let r := (⌊y⌋.toNat).sqrt
  if (r : ℚ)^2 < y then r+1 else r

/-- Soundness of the rational upper rounding of square roots. -/
theorem sqrt_le_chordSqrtUpperNumerator (S : ℕ) (hS : 0 < S) (x : ℚ) (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (chordSqrtUpperNumerator S x : ℝ)/(S : ℝ) := by
  let y := x * (S : ℚ)^2
  let r := (⌊y⌋.toNat).sqrt
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hr : y ≤ (chordSqrtUpperNumerator S x : ℚ)^2 := by
    change y ≤ ((if (r : ℚ)^2 < y then r+1 else r : ℕ) : ℚ)^2
    split
    · have hNat := Nat.lt_succ_sqrt' ⌊y⌋.toNat
      have hInt : 0 ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy)
      have h : ⌊y⌋.toNat+1 ≤ (r+1)^2 := hNat
      have hq : (⌊y⌋ : ℚ)+1 ≤ ((r+1 : ℕ) : ℚ)^2 := by
        have hCast : (⌊y⌋.toNat : ℚ) = (⌊y⌋ : ℚ) := by
          exact_mod_cast (Int.toNat_of_nonneg hInt)
        have hc : ((⌊y⌋.toNat + 1 : ℕ) : ℚ) ≤ ((r+1 : ℕ) : ℚ)^2 := by exact_mod_cast h
        rwa [Nat.cast_add, hCast, Nat.cast_one] at hc
      exact (Int.lt_floor_add_one y).le.trans hq
    · exact le_of_not_gt (by assumption)
  have hreal : (y : ℝ) ≤ (chordSqrtUpperNumerator S x : ℝ)^2 := by exact_mod_cast hr
  rw [show (y : ℝ) = (x : ℝ)*(S : ℝ)^2 by simp [y]] at hreal
  have hscaled : (Real.sqrt (x : ℝ)*(S : ℝ))^2 ≤ (chordSqrtUpperNumerator S x : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hx)]
    exact hreal
  exact (le_div_iff₀ (by exact_mod_cast hS)).mpr
    ((sq_le_sq₀ (by positivity) (by positivity)).mp hscaled)

end Tridisk.Certificates
