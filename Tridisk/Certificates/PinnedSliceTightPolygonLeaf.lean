import Tridisk.Certificates.PinnedSliceChordArithmetic
import Mathlib.Tactic.FinCases

/-! Exact arithmetic for the tightest accepted six-tangent polygon row of
the pinned-slice certificate. This checks the ordered vertex chords, not the
assignment of this polygon to an entire analytic parameter cell. -/

namespace Tridisk.Certificates

/-- Representatives of the rational tangent polygon used for the row
`al = 201/2000`, `ar = 101/1000`, `ml = 6087/25000`. -/
def pinnedSliceTightPolygonVertices : Fin 10 → ℚ × ℚ := ![(0, -860986534025592451135464769252849/2790048132369502610673919800000000),
  (17744196542162213252621863/77956203781825998200000000, -114019367/400000000),
  (27766202307545813635541863/54569342647278198740000000, -16288481/70000000),
  (552201485351347634867571671/740583935927346982900000000, -146596329/950000000),
  (34447539484468213890821863/38978101890912999100000000, -16288481/300000000),
  (34447539484468213890821863/38978101890912999100000000, 16288481/300000000),
  (552201485351347634867571671/740583935927346982900000000, 146596329/950000000),
  (27766202307545813635541863/54569342647278198740000000, 16288481/70000000),
  (17744196542162213252621863/77956203781825998200000000, 114019367/400000000),
  (0, 860986534025592451135464769252849/2790048132369502610673919800000000)]
private def rowLattice : Fin 10 → ChordLatticePoint := ![(0, -30859200),
  (22761750, -28504841),
  (50882420, -23269258),
  (74562984, -15431192),
  (88376646, -5429493),
  (88376646, 5429493),
  (74562984, 15431192),
  (50882420, 23269258),
  (22761750, 28504841),
  (0, 30859200)]

private def minusTable : Fin 10 → Fin 10 → ℕ := ![
  ![0, 22883188, 51445388, 76142380, 91962501, 95536909, 87763541, 74289371, 63578194, 61718400],
  ![22883188, 0, 28603906, 53425539, 69554197, 73870520, 67924538, 58917989, 57009682, 63578194],
  ![51445388, 28603906, 0, 24944026, 41521973, 47216897, 45370629, 46538516, 58917989, 74289371],
  ![76142380, 53425539, 24944026, 0, 17054362, 25019701, 30862384, 45370629, 67924538, 87763541],
  ![91962501, 69554197, 41521973, 17054362, 0, 10858986, 25019701, 47216897, 73870520, 95536909],
  ![95536909, 73870520, 47216897, 25019701, 10858986, 0, 17054362, 41521973, 69554197, 91962501],
  ![87763541, 67924538, 45370629, 30862384, 25019701, 17054362, 0, 24944026, 53425539, 76142380],
  ![74289371, 58917989, 46538516, 45370629, 47216897, 41521973, 24944026, 0, 28603906, 51445388],
  ![63578194, 57009682, 58917989, 67924538, 73870520, 69554197, 53425539, 28603906, 0, 22883188],
  ![61718400, 63578194, 74289371, 87763541, 95536909, 91962501, 76142380, 51445388, 22883188, 0]]

private def plusTable : Fin 10 → Fin 10 → ℕ := ![
  ![61718400, 63578194, 74289371, 87763541, 95536909, 91962501, 76142380, 51445388, 22883188, 0],
  ![63578194, 72955418, 90022337, 106782391, 116203624, 113508655, 98198901, 73830043, 45523500, 22883188],
  ![74289371, 90022337, 111901368, 131279375, 142185463, 140397097, 125690035, 101764840, 73830043, 51445388],
  ![87763541, 106782391, 131279375, 152286051, 164269569, 163246308, 149125968, 125690035, 98198901, 76142380],
  ![95536909, 116203624, 142185463, 164269569, 177086544, 176753292, 163246308, 140397097, 113508655, 91962501],
  ![91962501, 113508655, 140397097, 163246308, 176753292, 177086544, 164269569, 142185463, 116203624, 95536909],
  ![76142380, 98198901, 125690035, 149125968, 163246308, 164269569, 152286051, 131279375, 106782391, 87763541],
  ![51445388, 73830043, 101764840, 125690035, 140397097, 142185463, 131279375, 111901368, 90022337, 74289371],
  ![22883188, 45523500, 73830043, 98198901, 113508655, 116203624, 106782391, 90022337, 72955418, 63578194],
  ![0, 22883188, 51445388, 76142380, 91962501, 95536909, 87763541, 74289371, 63578194, 61718400]]

private theorem rowRound :
    chordRound 100000000 ∘ pinnedSliceTightPolygonVertices = rowLattice := by
  funext j
  fin_cases j <;> decide +kernel

private theorem ceil_le_of_le_sq {n r : ℕ} (h : n ≤ r^2) : chordCeilSqrt n ≤ r := by
  unfold chordCeilSqrt
  split
  · rename_i hn
    apply Nat.succ_le_of_lt
    exact Nat.lt_of_not_ge (fun hr => (not_lt_of_ge
      (h.trans (Nat.pow_le_pow_left hr 2))) hn)
  · exact Nat.le_of_not_gt (fun hr => not_lt_of_ge ((Nat.sqrt_le' n).trans h)
      (Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)))

private theorem minusCheck (i j : Fin 10) :
    (((rowLattice i).1-(rowLattice j).1)^2 +
      ((rowLattice i).2-(rowLattice j).2)^2 : ℤ).toNat ≤ (minusTable i j)^2 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem plusCheck (i j : Fin 10) :
    (((rowLattice i).1+(rowLattice j).1)^2 +
      ((rowLattice i).2+(rowLattice j).2)^2 : ℤ).toNat ≤ (plusTable i j)^2 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem tripleCheck :
    ∀ i j k : Fin 10, i ≤ j → j ≤ k →
      minusTable i j + minusTable j k + plusTable k i + 9 ≤ 194783997 := by
  decide +kernel

/-- The exact half-perimeter is at most 194783997/200000000 for every ordered
triple in the tight row. Its upper cap lies 3/200000000 below `4 ml`. -/
theorem pinnedSliceTightPolygon_half_chord_sum_le {i j k : Fin 10}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (‖chordRationalPoint (pinnedSliceTightPolygonVertices i) -
        chordRationalPoint (pinnedSliceTightPolygonVertices j)‖ +
     ‖chordRationalPoint (pinnedSliceTightPolygonVertices j) -
        chordRationalPoint (pinnedSliceTightPolygonVertices k)‖ +
     ‖chordRationalPoint (pinnedSliceTightPolygonVertices k) +
        chordRationalPoint (pinnedSliceTightPolygonVertices i)‖)/2 ≤
        (194783997 : ℝ)/200000000 := by
  let P := pinnedSliceTightPolygonVertices
  have hm (a b : Fin 10) :
      chordLatticeMinus (rowLattice a) (rowLattice b) ≤ minusTable a b + 3 :=
    Nat.add_le_add_right (ceil_le_of_le_sq (minusCheck a b)) 3
  have hp (a b : Fin 10) :
      chordLatticePlus (rowLattice a) (rowLattice b) ≤ plusTable a b + 3 :=
    Nat.add_le_add_right (ceil_le_of_le_sq (plusCheck a b)) 3
  have hbound : chordLatticeMinus (rowLattice i) (rowLattice j) +
      chordLatticeMinus (rowLattice j) (rowLattice k) +
      chordLatticePlus (rowLattice k) (rowLattice i) ≤ 194783997 := by
    have hcheck := tripleCheck i j k hij hjk
    have hleft := hm i j
    have hright := hm j k
    have hsum := hp k i
    omega
  have hr (i : Fin 10) : chordRound 100000000 (P i) = rowLattice i := congrFun rowRound i
  have h₁ := scaled_chord_minus_le 100000000 (P i) (P j)
  have h₂ := scaled_chord_minus_le 100000000 (P j) (P k)
  have h₃ := scaled_chord_plus_le 100000000 (P k) (P i)
  rw [hr, hr] at h₁ h₂ h₃
  have hcast : (chordLatticeMinus (rowLattice i) (rowLattice j) : ℝ) +
      chordLatticeMinus (rowLattice j) (rowLattice k) +
      chordLatticePlus (rowLattice k) (rowLattice i) ≤ 194783997 := by
    exact_mod_cast hbound
  change (‖chordRationalPoint (P i) - chordRationalPoint (P j)‖ +
    ‖chordRationalPoint (P j) - chordRationalPoint (P k)‖ +
    ‖chordRationalPoint (P k) + chordRationalPoint (P i)‖) / 2 ≤ _
  norm_num at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, hcast]

end Tridisk.Certificates
