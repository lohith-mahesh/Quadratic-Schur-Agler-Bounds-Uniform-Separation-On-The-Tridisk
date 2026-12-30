import Tridisk.Certificates.IntervalExpressions
import Mathlib.Data.Matrix.Notation

/-! The real contact tests are ordered by the position of the exceptional
coordinate, conjugation, and the eight common rotations. The coefficient
chart contains ten real and seven imaginary coordinates. -/

namespace Tridisk.Certificates.ContactMinor

abbrev Expr := IntervalExpr 3
abbrev Pair := Expr × Expr

def integer (n : ℤ) : Expr := .rational n 1

def pair (a b : ℤ) : Pair := (integer a, integer b)

def addPair (x y : Pair) : Pair := (.add x.1 y.1, .add x.2 y.2)

def conjugate (x : Pair) : Pair := (x.1, .neg x.2)

def mulPair (x y : Pair) : Pair :=
  (.add (.mul x.1 y.1) (.neg (.mul x.2 y.2)), .add (.mul x.1 y.2) (.mul x.2 y.1))

def scalePair (x : Pair) (r : Expr) : Pair := (.mul r x.1, .mul r x.2)

noncomputable def evalPair (x : Fin 3 → ℝ) (u : Pair) : ℂ :=
  ⟨u.1.eval x, u.2.eval x⟩

theorem eval_pair (x : Fin 3 → ℝ) (a b : ℤ) :
    evalPair x (pair a b) = ⟨a, b⟩ := by
  apply Complex.ext <;> simp [evalPair, pair, integer, IntervalExpr.eval]

theorem eval_addPair (x : Fin 3 → ℝ) (a b : Pair) :
    evalPair x (addPair a b) = evalPair x a + evalPair x b := by rfl

theorem eval_conjugate (x : Fin 3 → ℝ) (a : Pair) :
    evalPair x (conjugate a) = star (evalPair x a) := by rfl

theorem eval_mulPair (x : Fin 3 → ℝ) (a b : Pair) :
    evalPair x (mulPair a b) = evalPair x a * evalPair x b := by
  apply Complex.ext <;> simp [evalPair, mulPair, IntervalExpr.eval, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

def sqrt13 : Expr := .coordinate 0

def wReal : Expr := .mul (.add sqrt13 (integer (-7))) (.rational 1 4)

def wImag : Expr := .coordinate 1

def halfSqrt2 : Expr := .coordinate 2

def rotation (k : Fin 8) : Pair :=
  ![pair 1 0, (halfSqrt2, halfSqrt2), pair 0 1, (.neg halfSqrt2, halfSqrt2),
    pair (-1) 0, (.neg halfSqrt2, .neg halfSqrt2), pair 0 (-1), (halfSqrt2, .neg halfSqrt2)] k

def contact (r : Fin 48) (j : Fin 3) : Pair :=
  mulPair (rotation ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩)
    (if j.val = r.val / 16 then
      (wReal, if r.val % 16 < 8 then wImag else .neg wImag)
      else pair 1 0)

def contactPowers (r : Fin 48) : Fin 10 → Pair :=
  let x := contact r 0
  let y := contact r 1
  let z := contact r 2
  ![pair 1 0, x, y, z, mulPair x x, mulPair y y, mulPair z z,
    mulPair x y, mulPair x z, mulPair y z]

def qStarValue (r : Fin 48) : Pair :=
  let m := contactPowers r
  addPair (scalePair (addPair (addPair (m 4) (m 5)) (m 6))
      (.mul (.add (integer 1) sqrt13) (.rational 1 6)))
    (scalePair (addPair (addPair (m 7) (m 8)) (m 9)) (integer (-2)))

def contactBasis (r : Fin 48) (c : Fin 17) : Pair :=
  if hc : c.val < 10 then contactPowers r ⟨c.val, hc⟩
  else mulPair (pair 0 1)
    (contactPowers r (![0, 1, 2, 3, 7, 8, 9] (⟨c.val - 10, by omega⟩ : Fin 7)))

def contactEntry (r : Fin 48) (c : Fin 17) : Expr :=
  (mulPair (conjugate (qStarValue r)) (contactBasis r c)).1

def rows : Fin 14 → Fin 48 := ![0, 5, 10, 13, 16, 21, 24, 26, 29, 32, 34, 37, 42, 45]

def columns : Fin 14 → Fin 17 := ![0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- Numerators of the approximate inverse. Its denominator is 1000. -/
def inverseNumerator : Fin 14 → Fin 14 → ℤ :=
  ![![16, -16, -16, 16, -39, 39, 78, -76, -2, 76, -78, 2, 39, -39],
    ![-10, 10, 9, -9, 23, -23, 45, -23, -23, 17, 51, -67, -24, 24],
    ![55, -55, 12, -12, -42, 42, 45, -25, -20, 17, 51, -67, -24, 24],
    ![55, -55, 12, -12, 23, -23, 45, -23, -23, -49, 51, -2, -26, 26],
    ![-46, -8, -46, -8, -27, -27, -27, -25, -2, 23, -27, 16, 22, -9],
    ![-46, -8, -46, -8, 22, -9, -27, 23, 16, -25, -27, -2, -27, -27],
    ![2, 10, 2, 10, -27, -27, -27, -25, -2, -25, -27, -2, -27, -27],
    ![-25, 25, -25, 25, -28, 28, 4, -29, 24, -29, 4, 24, -28, 28],
    ![9, -9, -10, 10, -24, 24, 51, 17, -67, -23, 45, -23, 23, -23],
    ![12, -12, 55, -55, -26, 26, 51, -49, -2, -23, 45, -23, 23, -23],
    ![12, -12, 55, -55, -24, 24, 51, 17, -67, -25, 45, -20, -42, 42],
    ![-7, -56, 7, 56, -119, 56, 158, -114, 18, 69, -158, -118, 163, 44],
    ![-7, -56, 7, 56, -163, -44, 158, -69, 118, 114, -158, -18, 119, -56],
    ![-51, -156, 51, 156, -119, 56, 158, -114, 18, 114, -158, -18, 119, -56]]

noncomputable def exactParameters : Fin 3 → ℝ :=
  ![Real.sqrt 13, Real.sqrt (1 - ((Real.sqrt 13 - 7) / 4)^2), Real.sqrt 2 / 2]

noncomputable def contactMatrix : Matrix (Fin 48) (Fin 17) ℝ :=
  fun r c => (contactEntry r c).eval exactParameters

noncomputable def minor : Matrix (Fin 14) (Fin 14) ℝ :=
  fun i j => contactMatrix (rows i) (columns j)

noncomputable def approximateInverse : Matrix (Fin 14) (Fin 14) ℝ :=
  fun i j => (inverseNumerator i j : ℝ) / 1000

def scale : ℤ := 100000000000000

def parameterBox : Box 3 :=
  ![⟨360555127546398, 360555127546399⟩, ⟨52901546861218, 52901546861222⟩,
    ⟨70710678118654, 70710678118655⟩]

end Tridisk.Certificates.ContactMinor
