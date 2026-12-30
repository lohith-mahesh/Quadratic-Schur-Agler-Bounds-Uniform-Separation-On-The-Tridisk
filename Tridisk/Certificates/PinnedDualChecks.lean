import Lean.Elab.Tactic

/-!
# Exact pinned dual checks

The Appendix B.4 entries are integral after a positive common rescaling.
Each check verifies symmetry, exact divisibility, and positive pivots in
Bareiss elimination of the three dual blocks and the residual. The pivots
are the leading principal minors by the fraction-free elimination identity;
the checker does not formalize that identity or the dual bound on the norm.
-/

namespace Tridisk.Certificates.PinnedDual

private abbrev IntMatrix := Array (Array Int)

private def tabulate (n : Nat) (entry : Nat → Nat → Int) : IntMatrix :=
  (List.range n).toArray.map fun i => (List.range n).toArray.map (entry i)

private def entry (A : IntMatrix) (i j : Nat) : Int :=
  A[i]?.getD #[] |>.getD j 0

private def symmetric (A : IntMatrix) : Bool :=
  let indices := List.range A.size
  A.all (fun row => row.size == A.size) &&
    indices.all fun i => indices.all fun j => entry A i j == entry A j i

/-- Fraction-free symmetric elimination. At each step choose the leading pivot
and require exact division in every entry of the next Schur block. -/
private def positivePivots : Nat → Int → IntMatrix → Bool
  | 0, _, _ => true
  | n + 1, divisor, A =>
    let pivot := entry A 0 0
    let products := tabulate n fun i j =>
      pivot * entry A (i + 1) (j + 1) - entry A (i + 1) 0 * entry A 0 (j + 1)
    pivot > 0 && products.all (fun row => row.all (fun x => x % divisor == 0)) &&
      positivePivots n pivot (products.map fun row => row.map (· / divisor))

private def verifies (A : IntMatrix) : Bool :=
  symmetric A && positivePivots A.size 1 A

private def q1 (flat : Bool) : IntMatrix :=
  if flat then #[
    #[4727744969, -639797915, 1005603349, -1118560232],
    #[-639797915, 668617432, -405603641, 294680661],
    #[1005603349, -405603641, 498663477, -261143431],
    #[-1118560232, 294680661, -261143431, 319639602]]
  else #[
    #[4722219599, -639283103, 1018818034, -1098078939],
    #[-639283103, 664680649, -403699213, 298558949],
    #[1018818034, -403699213, 509256060, -243695627],
    #[-1098078939, 298558949, -243695627, 325814376]]

private def q3 (flat : Bool) : IntMatrix :=
  if flat then #[
    #[1598466708, 520064594, 520064594, 0],
    #[520064594, 762307945, -300539740, 111948717],
    #[520064594, -300539740, 762307945, -111948717],
    #[0, 111948717, -111948717, 128938806]]
  else #[
    #[1567209556, 503092478, 503092478, 0],
    #[503092478, 764063951, -322894315, 102373788],
    #[503092478, -322894315, 764063951, -102373788],
    #[0, 102373788, -102373788, 115736857]]

private def conjugateSecond (A : IntMatrix) : IntMatrix :=
  tabulate 4 fun i j =>
    let perm := (#[0, 2, 1, 3] : Array Nat)
    let x := entry A (perm.getD i 0) (perm.getD j 0)
    if (i == 3) != (j == 3) then -x else x

/-- The three dual blocks multiplied by 10^10. -/
private def dualBlocks (flat : Bool) : List IntMatrix :=
  let first := q1 flat
  [first, conjugateSecond first, q3 flat].map fun Q =>
    tabulate 4 fun i j => entry Q i j + if i == j then
      if i == 0 then 40000 else 10000
    else 0

/-- Coefficient vector in the order 1, x, y, z, x², y², z², xy, xz, yz,
multiplied by 1000 times the denominator of the seventh entry. -/
private def coefficientNumerators (d D : Int) : Array Int :=
  #[167 * D, -407 * D, -407 * D, 0, 111 * D, 111 * D, d, -225 * D, 180 * D, -180 * D]

private def shifts : List (List Nat) :=
  [[1, 4, 7, 8], [2, 7, 5, 9], [3, 8, 9, 6]]

/-- The residual multiplied by 10^10 times the squared parameter denominator. -/
private def residual (flat : Bool) : IntMatrix :=
  let D : Int := if flat then 21972823 else 1
  let d : Int := if flat then 532542600 else 22
  let c := coefficientNumerators d D
  let terms := (dualBlocks flat).zip shifts
  tabulate 10 fun i j =>
    let bound := if i == 0 && j == 0 then 12321 * 10 ^ 6 * D ^ 2 else 0
    let defect := terms.foldl (init := 0) fun acc (Z, shift) =>
      acc + entry Z (shift.idxOf i) (shift.idxOf j) - entry Z i j
    bound - 10 ^ 4 * c.getD i 0 * c.getD j 0 + D ^ 2 * defect

def check (flat : Bool) : Bool :=
  (dualBlocks flat).all verifies && verifies (residual flat)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem fourContactBase : check false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem flatContactBase : check true = true := by decide +kernel

/-- The integer dual matrices used in the semantic certificate. -/
def dualBlockEntry (flat : Bool) (k : Fin 3) (i j : Fin 4) : Int :=
  entry ((dualBlocks flat)[k.val]?.getD #[]) i.val j.val

/-- The positive common denominator of the seventh coefficient. -/
def parameterDenominator (flat : Bool) : Int := if flat then 21972823 else 1

def parameterNumerator (flat : Bool) : Int := if flat then 532542600 else 22

def baseCoefficientNumerator (flat : Bool) (i : Fin 10) : Int :=
  (coefficientNumerators (parameterNumerator flat) (parameterDenominator flat)).getD i.val 0

/-- A unit of the residual's common scale, after dividing out the
parameter denominator, is reserved for a strict final norm bound. -/
def strictResidualEntry (flat : Bool) (i j : Fin 10) : Int :=
  entry (residual flat) i.val j.val -
    if i = 0 ∧ j = 0 then parameterDenominator flat ^ 2 else 0

end Tridisk.Certificates.PinnedDual
