import Tridisk.Certificates.PinnedSliceChordArithmetic
import Tridisk.MixedDegree.PinnedSliceTangentCover

/-! Rational tangent polygon used by a pinned-slice numerical certificate.
The intersections are represented by low-degree rational formulas in two
consecutive parameters, rather than supplied as trusted geometric data. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

structure PinnedPolygon where
  subdivisions : ℕ
  count : ℕ
  scaleX : ℚ
  scaleY : ℚ
  shiftLow : ℚ
  deriving DecidableEq

namespace PinnedPolygon

def shift (P : PinnedPolygon) : ℚ := 2*P.shiftLow/P.scaleX

def parameter (P : PinnedPolygon) (i : ℕ) : ℚ :=
  ((P.count-i : ℕ) : ℚ)/P.subdivisions

def tangentX (t : ℚ) : ℚ := (1-t^2)/(1+t^2)

def tangentY (t : ℚ) : ℚ := 2*t/(1+t^2)

private def intersectionX (s t : ℚ) : ℚ := (1-s*t)/(1+s*t)

private def intersectionY (s t : ℚ) : ℚ := (s+t)/(1+s*t)

def x (P : PinnedPolygon) : ℕ → ℚ
  | 0 => 0
  | i+1 => intersectionX (P.parameter (i+1)) (P.parameter i)-P.shift

def y (P : PinnedPolygon) : ℕ → ℚ
  | 0 => (1-tangentX (P.parameter 0)*P.shift)/tangentY (P.parameter 0)
  | i+1 => intersectionY (P.parameter (i+1)) (P.parameter i)

/-- Right-half polygon points in the order used by the finite chord check.
The lower quadrant starts at the vertical axis and the upper quadrant ends there. -/
def vertex (P : PinnedPolygon) :
    Fin ((P.count+1)+(P.count+1)) → ℚ × ℚ :=
  Fin.addCases
    (fun i => (P.scaleX*P.x i,P.scaleY*(-P.y i)))
    (fun i => (P.scaleX*P.x i.rev,P.scaleY*P.y i.rev))

private theorem parameter_nonneg (P : PinnedPolygon) (i : ℕ) :
    0 ≤ P.parameter i := by unfold parameter; positivity

private theorem parameter_pos (P : PinnedPolygon) (hn : 0 < P.subdivisions)
    {i : ℕ} (hi : i < P.count) : 0 < P.parameter i := by
  unfold parameter
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hi) (by exact_mod_cast hn)

private theorem tangentY_pos {t : ℚ} (ht : 0 < t) : 0 < tangentY t := by
  unfold tangentY
  positivity

private theorem tangentX_le_one (t : ℚ) : tangentX t ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  nlinarith only [sq_nonneg t]

private theorem tangent_unit (t : ℚ) :
    tangentX t ^ 2 + tangentY t ^ 2 = 1 := by
  have h : (1+t^2 : ℚ) ≠ 0 := by positivity
  unfold tangentX tangentY
  field_simp [h]
  ring

private theorem intersection_eq_left {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentX s * intersectionX s t + tangentY s * intersectionY s t = 1 := by
  have h₁ : (1+s*t : ℚ) ≠ 0 := by positivity
  have h₂ : (1+s^2 : ℚ) ≠ 0 := by positivity
  unfold tangentX tangentY intersectionX intersectionY
  field_simp [h₁,h₂]
  ring

private theorem intersection_eq_right {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentX t * intersectionX s t + tangentY t * intersectionY s t = 1 := by
  simpa only [intersectionX, intersectionY, mul_comm s t, add_comm s t]
    using intersection_eq_left ht hs

private theorem y_nonneg (P : PinnedPolygon) (hn : 0 < P.subdivisions)
    (hk : 0 < P.count) (hc₀ : 0 ≤ P.shift) (hc₁ : P.shift ≤ 1) (i : ℕ) :
    0 ≤ P.y i := by
  cases i with
  | zero =>
    change 0 ≤ (1-tangentX (P.parameter 0)*P.shift)/tangentY (P.parameter 0)
    apply div_nonneg _ (tangentY_pos (P.parameter_pos hn hk)).le
    have h := mul_le_mul_of_nonneg_right (tangentX_le_one (P.parameter 0)) hc₀
    linarith only [h,hc₁]
  | succ i =>
    change 0 ≤ intersectionY (P.parameter (i+1)) (P.parameter i)
    unfold intersectionY
    have h₁ := P.parameter_nonneg i
    have h₂ := P.parameter_nonneg (i+1)
    positivity

private theorem tangent_eq (P : PinnedPolygon) (hn : 0 < P.subdivisions)
    {i : ℕ} (hi : i < P.count) :
    tangentX (P.parameter i) * (P.x i + P.shift) +
        tangentY (P.parameter i) * P.y i = 1 ∧
    tangentX (P.parameter i) * (P.x (i+1) + P.shift) +
        tangentY (P.parameter i) * P.y (i+1) = 1 := by
  constructor
  · cases i with
    | zero =>
      simp only [x,y,zero_add]
      have hq := (tangentY_pos (P.parameter_pos hn hi)).ne'
      rw [mul_div_cancel₀ _ hq]
      ring
    | succ i =>
      simp only [x,y,sub_add_cancel]
      exact intersection_eq_left (P.parameter_nonneg _) (P.parameter_nonneg _)
  · simp only [x,y,sub_add_cancel]
    exact intersection_eq_right (P.parameter_nonneg _) (P.parameter_nonneg _)

private theorem x_right (P : PinnedPolygon) (hk : 0 < P.count) :
    P.x P.count = 1-P.shift := by
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h0 : P.parameter (k+1)=0 := by
    simp [parameter,show P.count=k+1 by omega]
  rw [show P.count=k+1 by omega, x, h0]
  simp [intersectionX]

/-- The explicit rational polygon contains the whole scaled lens. -/
theorem covers (P : PinnedPolygon) (hn : 0 < P.subdivisions) (hk : 0 < P.count)
    (hA : 0 < P.scaleX) (hB : 0 < P.scaleY)
    (hc₀ : 0 ≤ P.shift) (hc₁ : P.shift ≤ 1)
    (z : ℂ)
    (hz : (|z.re|/(P.scaleX : ℝ)+2*(P.shiftLow : ℝ)/(P.scaleX : ℝ))^2+
        (z.im/(P.scaleY : ℝ))^2 ≤ 1) :
    z ∈ convexHull ℝ (Set.range (chordRationalPoint ∘ P.vertex) ∪
      Set.range (fun i => -chordRationalPoint (P.vertex i))) := by
  let W := chordRationalPoint ∘ P.vertex
  let V := Set.range W ∪ Set.range (fun i => -W i)
  change z ∈ convexHull ℝ V
  apply pinnedSliceLens_mem_convexHull_of_tangent_cover V P.count
    (fun i => (P.x i : ℝ)) (fun i => (P.y i : ℝ))
    (P.shift : ℝ) (P.scaleX : ℝ) (P.scaleY : ℝ) hk
  · exact_mod_cast hc₀
  · exact_mod_cast hA
  · exact_mod_cast hB
  · simp [x]
  · have h := P.x_right hk
    exact_mod_cast h.ge
  · intro i _
    exact_mod_cast P.y_nonneg hn hk hc₀ hc₁ i
  · intro i hi
    have hq := tangentY_pos (P.parameter_pos hn hi)
    have hu := tangent_unit (P.parameter i)
    have he := P.tangent_eq hn hi
    exact ⟨tangentX (P.parameter i), tangentY (P.parameter i), by exact_mod_cast hq,
      by exact_mod_cast hu, by exact_mod_cast he.1, by exact_mod_cast he.2⟩
  · intro i hi
    let j : Fin (P.count+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    apply Or.inl
    refine ⟨Fin.natAdd (P.count+1) j.rev,?_⟩
    simp only [W,vertex,Function.comp_apply,Fin.addCases_right,Fin.rev_rev,chordRationalPoint,Rat.cast_mul]
    rfl
  · intro i hi
    let j : Fin (P.count+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    apply Or.inl
    refine ⟨Fin.castAdd (P.count+1) j,?_⟩
    simp only [W,vertex,Function.comp_apply,Fin.addCases_left,
      chordRationalPoint,Rat.cast_mul,Rat.cast_neg]
    rfl
  · intro u hu
    rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    · exact Or.inl ⟨i,by rw [neg_neg]⟩
  · simpa only [shift,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using hz

end PinnedPolygon

end Tridisk.Certificates
