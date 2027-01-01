import Tridisk.Certificates.PinnedSliceReplayLinkedRows

namespace Tridisk.Certificates

private def joinBRow (i : ℕ) (b : RadialRawB) : Bool :=
  if hi : i < 2719 then
    let R := pinnedSliceReplayLeafHeader ⟨i,hi⟩
    decide (R.box.aLo=b.a.asRat ∧ R.box.mHi=b.m.asRat ∧ R.beta=b.beta.asRat)
  else true

def pinnedSliceReplayBLocalBlock (rows : List RadialRawB) (offset start size : ℕ) : Bool :=
  (List.zipWith (fun j row => joinBRow (offset+start+j) row)
    (List.range size) (rows.drop start)).all id

theorem pinnedSliceReplayBLocalBlock_sound {rows pre post : List RadialRawB}
    {offset start size i : ℕ} (split : radialRawBRows = pre ++ (rows ++ post))
    (hoff : offset = pre.length) (hrow : i < offset + rows.length)
    (h : pinnedSliceReplayBLocalBlock rows offset start size = true)
    (hlo : offset+start ≤ i) (hhi : i < offset+start+size) :
    pinnedSliceReplayBJoinNat i = true := by
  by_cases hi : i < 2719
  · let j := i-(offset+start)
    have hj₁ : j < size := by dsimp [j]; omega
    have hbL : j < (rows.drop start).length := by
      rw [List.length_drop]; dsimp [j]; omega
    let L := List.zipWith (fun k row => joinBRow (offset+start+k) row)
      (List.range size) (rows.drop start)
    have hj : j < L.length := by
      rw [show L = _ by rfl,List.length_zipWith,List.length_range]
      exact lt_min hj₁ hbL
    have hit : offset+start+j=i := by dsimp [j]; omega
    have idx : start+j = i - pre.length := by omega
    have ilt : i-pre.length < rows.length := by omega
    have hroweq : (pinnedSliceLinkedB ⟨i,hi⟩) = rows[i-pre.length] := by
      unfold pinnedSliceLinkedB
      simp only [split]
      rw [List.getElem_append_right (by omega),List.getElem_append_left ilt]
    have hvalue : L[j]'hj = joinBRow i (pinnedSliceLinkedB ⟨i,hi⟩) := by
      unfold L
      rw [List.getElem_zipWith,List.getElem_range,List.getElem_drop,hit,hroweq]
      congr 1
      simp only [idx]
    have hh : L[j]'hj = true := List.all_eq_true.mp h _ (List.getElem_mem hj)
    rw [hvalue,joinBRow,dif_pos hi] at hh
    simpa only [pinnedSliceReplayBJoinNat,dif_pos hi,pinnedSliceReplayBJoin] using hh
  · simp [pinnedSliceReplayBJoinNat,hi]

end Tridisk.Certificates

