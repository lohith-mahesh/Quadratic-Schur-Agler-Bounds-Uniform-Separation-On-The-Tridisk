import Tridisk.Certificates.PinnedSliceReplayBLocalBlock

namespace Tridisk.Certificates

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem segment0 : pinnedSliceReplayBLocalBlock radialRawBRows07 2450 30 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem segment1 : pinnedSliceReplayBLocalBlock radialRawBRows07 2450 50 20 = true := by
  decide +kernel

theorem pinnedSliceReplayBClosed_62 : pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 2480 40 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hjv := List.mem_range.mp hj
  let i := 2480 + j
  change pinnedSliceReplayBJoinNat i = true
  have hlo : 2480 ≤ i := by dsimp [i]; omega
  have hhi : i < 2520 := by dsimp [i]; omega
  by_cases h0 : i < 2500
  · refine pinnedSliceReplayBLocalBlock_sound
      (pre := radialRawBRows00 ++ radialRawBRows01 ++ radialRawBRows02 ++ radialRawBRows03 ++ radialRawBRows04 ++ radialRawBRows05 ++ radialRawBRows06) (post := [])
      (by simp only [radialRawBRows,List.append_assoc,List.nil_append,List.append_nil])
      (by norm_num [List.length_append,radialRawBRows00_length,radialRawBRows01_length,radialRawBRows02_length,radialRawBRows03_length,radialRawBRows04_length,radialRawBRows05_length,radialRawBRows06_length])
      (by simp only [radialRawBRows07_length]; omega) segment0 (by omega) (by omega)
  ·
    by_cases h1 : i < 2520
    · refine pinnedSliceReplayBLocalBlock_sound
        (pre := radialRawBRows00 ++ radialRawBRows01 ++ radialRawBRows02 ++ radialRawBRows03 ++ radialRawBRows04 ++ radialRawBRows05 ++ radialRawBRows06) (post := [])
        (by simp only [radialRawBRows,List.append_assoc,List.nil_append,List.append_nil])
        (by norm_num [List.length_append,radialRawBRows00_length,radialRawBRows01_length,radialRawBRows02_length,radialRawBRows03_length,radialRawBRows04_length,radialRawBRows05_length,radialRawBRows06_length])
        (by simp only [radialRawBRows07_length]; omega) segment1 (by omega) (by omega)
    ·
      omega

end Tridisk.Certificates
