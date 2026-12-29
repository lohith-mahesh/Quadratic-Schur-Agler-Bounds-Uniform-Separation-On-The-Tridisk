import Tridisk.Certificates.IntervalBoxes

/-! A reusable checker for real expressions on dyadic boxes. Rejected domains
give no certificate. In particular, inverses require a positive lower bound. -/

namespace Tridisk.Certificates

inductive IntervalExpr (d : ℕ)
  | rational (num den : ℤ)
  | coordinate (i : Fin d)
  | add (a b : IntervalExpr d)
  | neg (a : IntervalExpr d)
  | mul (a b : IntervalExpr d)
  | sq (a : IntervalExpr d)
  | recip (a : IntervalExpr d)
  | sqrt (a : IntervalExpr d)

namespace IntervalExpr

noncomputable def eval {d : ℕ} (x : Fin d → ℝ) : IntervalExpr d → ℝ
  | .rational n t => (n : ℝ) / t
  | .coordinate i => x i
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .mul a b => a.eval x * b.eval x
  | .sq a => a.eval x ^ 2
  | .recip a => (a.eval x)⁻¹
  | .sqrt a => Real.sqrt (a.eval x)

def enclosure {d : ℕ} (s : ℤ) (B : Box d) : IntervalExpr d → Option Interval
  | .rational n t => if 0 < t then some (Interval.encloseRational s n t) else none
  | .coordinate i => some (B i)
  | .add a b => do
    let u ← a.enclosure s B
    let v ← b.enclosure s B
    return u.add v
  | .neg a => do
    let u ← a.enclosure s B
    return u.neg
  | .mul a b => do
    let u ← a.enclosure s B
    let v ← b.enclosure s B
    return Interval.mul s u v
  | .sq a => do
    let u ← a.enclosure s B
    return Interval.sq s u
  | .recip a => do
    let u ← a.enclosure s B
    if 0 < u.lower then some (Interval.recip s u) else none
  | .sqrt a => do
    let u ← a.enclosure s B
    if 0 ≤ u.lower then some (Interval.sqrt s u) else none

/-- Any returned interval encloses the expression on the entire box. -/
theorem enclosure_sound {d : ℕ} (e : IntervalExpr d) {s : ℤ} {B : Box d}
    {x : Fin d → ℝ} (hs : 0 < s) (hx : B.Encloses s x)
    {I : Interval} (hI : e.enclosure s B = some I) :
    I.Encloses s (e.eval x) := by
  induction e generalizing I with
  | rational n t =>
    by_cases ht : 0 < t
    · have h := Option.some.inj (by simpa only [enclosure, if_pos ht] using hI)
      subst I
      exact Interval.encloses_rational s n t ht
    · simp [enclosure, ht] at hI
  | coordinate i =>
    have h := Option.some.inj (by simpa only [enclosure] using hI)
    subst I
    exact hx i
  | add a b ia ib =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      cases hb : b.enclosure s B with
      | none => simp [enclosure, ha, hb] at hI
      | some v =>
        have h : u.add v = I := by simpa [enclosure, ha, hb] using hI
        subst I
        exact Interval.encloses_add (ia ha) (ib hb)
  | neg a ia =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      have h : u.neg = I := by simpa [enclosure, ha] using hI
      subst I
      exact Interval.encloses_neg (ia ha)
  | mul a b ia ib =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      cases hb : b.enclosure s B with
      | none => simp [enclosure, ha, hb] at hI
      | some v =>
        have h : Interval.mul s u v = I := by simpa [enclosure, ha, hb] using hI
        subst I
        exact Interval.encloses_mul hs (ia ha) (ib hb)
  | sq a ia =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      have h : Interval.sq s u = I := by simpa [enclosure, ha] using hI
      subst I
      exact Interval.encloses_sq hs (ia ha)
  | recip a ia =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      by_cases hu : 0 < u.lower
      · have h : Interval.recip s u = I := by simpa [enclosure, ha, hu] using hI
        subst I
        exact Interval.encloses_recip hs hu (ia ha)
      · simp [enclosure, ha, hu] at hI
  | sqrt a ia =>
    cases ha : a.enclosure s B with
    | none => simp [enclosure, ha] at hI
    | some u =>
      by_cases hu : 0 ≤ u.lower
      · have h : Interval.sqrt s u = I := by simpa [enclosure, ha, hu] using hI
        subst I
        exact Interval.encloses_sqrt hs hu (ia ha)
      · simp [enclosure, ha, hu] at hI

def positiveOnBox {d : ℕ} (s : ℤ) (e : IntervalExpr d) (B : Box d) : Bool :=
  match e.enclosure s B with
  | some I => decide (0 < I.lower)
  | none => false

/-- A successful finite check proves strict positivity at every real point,
including subdivision boundaries. -/
theorem positive_on_subdivision {d : ℕ} (e : IntervalExpr d) {s : ℤ} (hs : 0 < s)
    (tree : BoxTree d) {B : Box d} (h : (tree.leaves B).all (e.positiveOnBox s) = true) :
    ∀ x, B.Encloses s x → 0 < e.eval x := by
  apply tree.certify _ h
  intro b hb x hx
  cases hI : e.enclosure s b with
  | none => simp [positiveOnBox, hI] at hb
  | some I =>
    have hp : 0 < I.lower := by simpa [positiveOnBox, hI] using hb
    have hp' : (0 : ℝ) < I.lower := by exact_mod_cast hp
    exact pos_of_mul_pos_right (hp'.trans_le (e.enclosure_sound hs hx hI).1)
      (by exact_mod_cast hs.le)

end IntervalExpr
end Tridisk.Certificates
