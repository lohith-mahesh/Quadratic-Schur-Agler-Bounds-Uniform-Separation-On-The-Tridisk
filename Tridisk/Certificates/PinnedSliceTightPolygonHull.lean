import Tridisk.Certificates.PinnedSliceTightPolygonLeaf
import Tridisk.MixedDegree.PinnedSlicePolygon

/-! Adjacent tangent chords cover the normalized lens for the concrete row. -/

noncomputable section

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- Horizontal semiaxis for the tight polygon row. -/
def pinnedSliceTightPolygonScaleX : ℝ := 131229793/100000000
/-- Vertical semiaxis for the tight polygon row. -/
def pinnedSliceTightPolygonScaleY : ℝ := 16288481/50000000
/-- Lower value of the horizontal gap parameter in this row. -/
def pinnedSliceTightPolygonLow : ℝ := 83516714711530003191/389781018909129991000

local notation "rowA" => pinnedSliceTightPolygonScaleX
local notation "rowB" => pinnedSliceTightPolygonScaleY
local notation "rowLow" => pinnedSliceTightPolygonLow

private def rowShift : ℝ := 16703342942306000638200000/51150882426774214529021863

private theorem rowShift_eq : rowShift = 2*rowLow/rowA := by
  norm_num [rowShift, pinnedSliceTightPolygonLow, pinnedSliceTightPolygonScaleX]

private def rowNormalized (j : Fin 10) : ℂ := ![
  ⟨0, -(581444756836534785686284219/613810589121290574348262356)⟩,
  ⟨17744196542162213252621863/102301764853548429058043726, -(7/8)⟩,
  ⟨138831011537729068177709315/358056176987419501703153041, -(5/7)⟩,
  ⟨552201485351347634867571671/971866766108710076051415397, -(9/19)⟩,
  ⟨34447539484468213890821863/51150882426774214529021863, -(1/6)⟩,
  ⟨34447539484468213890821863/51150882426774214529021863, 1/6⟩,
  ⟨552201485351347634867571671/971866766108710076051415397, 9/19⟩,
  ⟨138831011537729068177709315/358056176987419501703153041, 5/7⟩,
  ⟨17744196542162213252621863/102301764853548429058043726, 7/8⟩,
  ⟨0, 581444756836534785686284219/613810589121290574348262356⟩] j

private theorem normalized_pos (x y : ℝ) (hx : 0 ≤ x)
    (h : (|x|+rowShift)^2+y^2 ≤ 1) :
    (⟨x,y⟩ : ℂ) ∈ convexHull ℝ (Set.range rowNormalized) := by
  have hX : x ≤ 1-rowShift := by
    have hC : 0 ≤ x+rowShift := by
      have hc : (0:ℝ) ≤ rowShift := by norm_num [rowShift]
      linarith only [hx, hc]
    rw [abs_of_nonneg hx] at h
    have hS := (sq_le_sq₀ hC zero_le_one).1 (by nlinarith only [h, sq_nonneg y])
    linarith only [hS]
  by_cases h0 : x ≤ (17744196542162213252621863/102301764853548429058043726 : ℝ)
  · refine pinnedSliceLens_mem_convexHull_of_tangent_chord _ x y rowShift
      (5/13) (12/13) (0) (17744196542162213252621863/102301764853548429058043726) (581444756836534785686284219/613810589121290574348262356) (7/8) h hx
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
      (by norm_num [rowShift]) (by norm_num [rowShift]) ?_ ?_ ?_ ?_
    · exact hx
    · exact h0
    · exact ⟨9, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · by_cases h1 : x ≤ (138831011537729068177709315/358056176987419501703153041 : ℝ)
    · refine pinnedSliceLens_mem_convexHull_of_tangent_chord _ x y rowShift
        (3/5) (4/5) (17744196542162213252621863/102301764853548429058043726) (138831011537729068177709315/358056176987419501703153041) (7/8) (5/7) h hx
        (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
        (by norm_num [rowShift]) (by norm_num [rowShift]) ?_ ?_ ?_ ?_
      · exact (lt_of_not_ge h0).le
      · exact h1
      · exact ⟨8, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · by_cases h2 : x ≤ (552201485351347634867571671/971866766108710076051415397 : ℝ)
      · refine pinnedSliceLens_mem_convexHull_of_tangent_chord _ x y rowShift
          (4/5) (3/5) (138831011537729068177709315/358056176987419501703153041) (552201485351347634867571671/971866766108710076051415397) (5/7) (9/19) h hx
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
          (by norm_num [rowShift]) (by norm_num [rowShift]) ?_ ?_ ?_ ?_
        · exact (lt_of_not_ge h1).le
        · exact h2
        · exact ⟨7, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · refine pinnedSliceLens_mem_convexHull_of_tangent_chord _ x y rowShift
            (35/37) (12/37) (552201485351347634867571671/971866766108710076051415397) (34447539484468213890821863/51150882426774214529021863) (9/19) (1/6) h hx
            (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
            (by norm_num [rowShift]) (by norm_num [rowShift]) ?_ ?_ ?_ ?_
        · exact (lt_of_not_ge h2).le
        · norm_num [rowShift] at hX ⊢; exact hX
        · exact ⟨6, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩

private def rowScale : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨rowA*z.re, rowB*z.im⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' s z := by
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private theorem rowScale_vertex (i : Fin 10) :
    rowScale (rowNormalized i) = chordRationalPoint (pinnedSliceTightPolygonVertices i) := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [rowScale, rowNormalized, pinnedSliceTightPolygonScaleX, pinnedSliceTightPolygonScaleY, chordRationalPoint,
      pinnedSliceTightPolygonVertices]

/-- Both halves of the scaled lens are covered by the same exact polygon and
its reflection through the origin. -/
theorem pinnedSliceTightPolygon_mem_convexHull (z : ℂ)
    (h : (|z.re|/rowA+2*rowLow/rowA)^2+(z.im/rowB)^2 ≤ 1) :
    z ∈ convexHull ℝ
      (Set.range (chordRationalPoint ∘ pinnedSliceTightPolygonVertices) ∪
       Set.range (fun i => -chordRationalPoint (pinnedSliceTightPolygonVertices i))) := by
  rw [← rowShift_eq] at h
  let W := chordRationalPoint ∘ pinnedSliceTightPolygonVertices
  let K := Set.range W ∪ Set.range (fun i => -W i)
  change z ∈ convexHull ℝ K
  have hA : 0 < rowA := by norm_num [pinnedSliceTightPolygonScaleX]
  have hB : 0 < rowB := by norm_num [pinnedSliceTightPolygonScaleY]
  have positiveCover (u : ℂ) (hu : 0 ≤ u.re)
      (h : (|u.re|/rowA+rowShift)^2+(u.im/rowB)^2 ≤ 1) :
      u ∈ convexHull ℝ K := by
    let v : ℂ := ⟨u.re/rowA, u.im/rowB⟩
    have h' := normalized_pos (u.re/rowA) (u.im/rowB) (div_nonneg hu hA.le)
      (by rwa [abs_div, abs_of_nonneg hA.le])
    have he : rowScale v = u := by
      apply Complex.ext <;> change _ * (_ / _) = _
      · field_simp [hA.ne']
      · field_simp [hB.ne']
    have hmem : u ∈ rowScale '' convexHull ℝ (Set.range rowNormalized) := ⟨v,h',he⟩
    rw [LinearMap.image_convexHull] at hmem
    apply convexHull_mono _ hmem
    rintro w ⟨v,⟨i,rfl⟩,rfl⟩
    exact Or.inl ⟨i,(rowScale_vertex i).symm⟩
  by_cases hz : 0 ≤ z.re
  · exact positiveCover z hz h
  have hNeg : -z ∈ convexHull ℝ K :=
    positiveCover (-z) (by simp [le_of_lt (lt_of_not_ge hz)]) (by simpa [neg_div, neg_sq] using h)
  let N : ℂ →ₗ[ℝ] ℂ := -LinearMap.id
  have hmem : z ∈ N '' convexHull ℝ K := ⟨-z,hNeg,by simp [N]⟩
  rw [LinearMap.image_convexHull] at hmem
  apply convexHull_mono _ hmem
  rintro w ⟨v, (⟨i,rfl⟩ | ⟨i,rfl⟩), rfl⟩
  · exact Or.inr ⟨i, by simp [N]⟩
  · exact Or.inl ⟨i, by simp [N]⟩

end Tridisk.Certificates
