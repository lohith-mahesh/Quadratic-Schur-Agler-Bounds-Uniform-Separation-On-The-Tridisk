import Tridisk.FreeCoordinate.HistoricalMesh.IntervalSoundness
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter000
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter001
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter010
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter011
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter020
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter021
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter030
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter031
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter100
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter101
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter110
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter111
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter120
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter121
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter130
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter131
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter200
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter201
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter210
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter211
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter220
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter221
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter230
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter231
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter300
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter301
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter310
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter311
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter321
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter330
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter331

/-! Literal replay of the historical rounded-grid maximum, its two attaining triples, and the first attaining index. This covers the exact discrete mesh only, not the original continuous rounding and angular interpolation proof or any unrestricted tridisk norm equality. -/
namespace Tridisk.FreeCoordinate.HistoricalMesh
theorem checkedQuarters (a b c : Nat) (ha : a<4) (hb : b<4) (hc : c<2) :
    (qua a b c).Pass := by
  interval_cases a <;> interval_cases b <;> interval_cases c
  · exact hints_sound (qua 0 0 0) data000 accepted000
  · exact hints_sound (qua 0 0 1) data001 accepted001
  · exact hints_sound (qua 0 1 0) data010 accepted010
  · exact hints_sound (qua 0 1 1) data011 accepted011
  · exact hints_sound (qua 0 2 0) data020 accepted020
  · exact hints_sound (qua 0 2 1) data021 accepted021
  · exact hints_sound (qua 0 3 0) data030 accepted030
  · exact hints_sound (qua 0 3 1) data031 accepted031
  · exact hints_sound (qua 1 0 0) data100 accepted100
  · exact hints_sound (qua 1 0 1) data101 accepted101
  · exact hints_sound (qua 1 1 0) data110 accepted110
  · exact hints_sound (qua 1 1 1) data111 accepted111
  · exact hints_sound (qua 1 2 0) data120 accepted120
  · exact hints_sound (qua 1 2 1) data121 accepted121
  · exact hints_sound (qua 1 3 0) data130 accepted130
  · exact hints_sound (qua 1 3 1) data131 accepted131
  · exact hints_sound (qua 2 0 0) data200 accepted200
  · exact hints_sound (qua 2 0 1) data201 accepted201
  · exact hints_sound (qua 2 1 0) data210 accepted210
  · exact hints_sound (qua 2 1 1) data211 accepted211
  · exact hints_sound (qua 2 2 0) data220 accepted220
  · exact hints_sound (qua 2 2 1) data221 accepted221
  · exact hints_sound (qua 2 3 0) data230 accepted230
  · exact hints_sound (qua 2 3 1) data231 accepted231
  · exact hints_sound (qua 3 0 0) data300 accepted300
  · exact hints_sound (qua 3 0 1) data301 accepted301
  · exact hints_sound (qua 3 1 0) data310 accepted310
  · exact hints_sound (qua 3 1 1) data311 accepted311
  · exact hints_sound (qua 3 2 0) data320 accepted320
  · exact hints_sound (qua 3 2 1) data321 accepted321
  · exact hints_sound (qua 3 3 0) data330 accepted330
  · exact hints_sound (qua 3 3 1) data331 accepted331

theorem half (i j k : Nat) (hi : i<448) (hj : j<448) (hk : k<224) :
    eval i j k < maximum ∨ (i=239 ∧ j=227 ∧ k=26 ∧ eval i j k = maximum) := by
  let a := i/112
  let b := j/112
  let c := k/112
  have ha : a<4 := by dsimp [a]; omega
  have hb : b<4 := by dsimp [b]; omega
  have hc : c<2 := by dsimp [c]; omega
  have h : (qua a b c).He i j k := by
    simp only [qua, Box.He, ABox.He]
    dsimp [a,b,c]
    omega
  exact checkedQuarters a b c ha hb hc i j k h

theorem node_shift (k : Nat) (h : k < 224) : node (k+224) = gscale (-1) (node k) := by
  have hmod : (k+224)%112 = k%112 := by omega
  have hdiv : (k+224)/112 = k/112+2 := by omega
  unfold node
  rw [hmod,hdiv]
  by_cases hk : k<112
  · have hz : k/112=0 := by omega
    simp [hz,gscale]
  · have ho : k/112=1 := by omega
    simp [ho,gscale]

theorem symmetry (a b c : G) : out b a (gscale (-1) c) = out a b c := by
  apply Prod.ext <;> simp only [out,gadd,gmul,gscale] <;> ring

theorem shift_eval (i j k : Nat) (h : k<224) : eval i j (k+224) = eval j i k := by
  simp only [eval, node_shift k h, symmetry]

theorem historical_grid (i j k : Nat) (hi : i<448) (hj : j<448) (hk : k<448) :
    eval i j k ≤ maximum ∧ (eval i j k = maximum ↔
      (i=239 ∧ j=227 ∧ k=26) ∨ (i=227 ∧ j=239 ∧ k=250)) := by
  have h₁ : eval 239 227 26 = maximum := by decide
  have h₂ : eval 227 239 250 = maximum := by decide
  have rev : ((i=239 ∧ j=227 ∧ k=26) ∨ (i=227 ∧ j=239 ∧ k=250)) →
      eval i j k = maximum := by
    rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact h₁
    · exact h₂
  by_cases h : k<224
  · rcases half i j k hi hj h with h'|⟨hi',hj',hk',h'⟩
    · exact ⟨h'.le,⟨fun he => (h'.ne he).elim,rev⟩⟩
    · exact ⟨h'.le,⟨fun _ => Or.inl ⟨hi',hj',hk'⟩,rev⟩⟩
  · have hsmall : k-224<224 := by omega
    have hsum : k-224+224=k := by omega
    have he : eval i j k = eval j i (k-224) := by
      rw [← shift_eval i j (k-224) hsmall,hsum]
    rcases half j i (k-224) hj hi hsmall with h'|⟨hj',hi',hk',h'⟩
    · rw [← he] at h'
      exact ⟨h'.le,⟨fun h => (h'.ne h).elim,rev⟩⟩
    · rw [← he] at h'
      exact ⟨h'.le,⟨fun _ => Or.inr ⟨hi',hj',by omega⟩,rev⟩⟩

theorem historical_attainment :
    eval 227 239 250 = maximum ∧ eval 239 227 26 = maximum := by decide

theorem historical_first_index (i j k : Nat) (hi : i<448) (hj : j<448) (hk : k<448)
    (h : eval i j k = maximum) :
    227 < i ∨ (i=227 ∧ (239<j ∨ (j=239 ∧ 250≤k))) := by
  rcases ((historical_grid i j k hi hj hk).2.mp h) with (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> decide

#print axioms historical_grid
#print axioms historical_attainment
#print axioms historical_first_index

/-- Rounded Cayley node, directly from integer rational arithmetic. -/
def historicalNode (i : Nat) : G :=
  let g := Tridisk.FreeCoordinate.HistoricalMesh.Nodes.quarter (i % 112)
  match i / 112 with
  | 0 => g
  | 1 => (-g.2,g.1)
  | 2 => (-g.1,-g.2)
  | _ => (g.2,-g.1)
theorem node_exact (i : Nat) : node i = historicalNode i := by
  unfold node historicalNode
  rw [Tridisk.FreeCoordinate.HistoricalMesh.Nodes.cache_exact _ (Nat.mod_lt _ (by decide))]
  rfl

/-- Squared modulus of 10^9 times the original mesh polynomial. -/
def historicalEval (i j k : Nat) : Int :=
  let p := out (historicalNode i) (historicalNode j) (historicalNode k)
  dot p p
theorem eval_exact (i j k : Nat) : eval i j k = historicalEval i j k := by
  simp only [eval,historicalEval,node_exact]

theorem historical_mesh_exact (i j k : Nat) (hi : i<448) (hj : j<448) (hk : k<448) :
    historicalEval i j k ≤ maximum ∧ (historicalEval i j k = maximum ↔
      (i=239 ∧ j=227 ∧ k=26) ∨ (i=227 ∧ j=239 ∧ k=250)) := by
  simpa only [← eval_exact] using historical_grid i j k hi hj hk

theorem historical_mesh_attainment :
    historicalEval 227 239 250 = maximum ∧ historicalEval 239 227 26 = maximum := by
  simpa only [← eval_exact] using historical_attainment

theorem historical_mesh_first (i j k : Nat) (hi : i<448) (hj : j<448) (hk : k<448)
    (h : historicalEval i j k = maximum) :
    227 < i ∨ (i=227 ∧ (239<j ∨ (j=239 ∧ 250≤k))) :=
  historical_first_index i j k hi hj hk (by rwa [eval_exact])

#print axioms historical_mesh_first
#print axioms historical_mesh_exact
#print axioms historical_mesh_attainment

end Tridisk.FreeCoordinate.HistoricalMesh
