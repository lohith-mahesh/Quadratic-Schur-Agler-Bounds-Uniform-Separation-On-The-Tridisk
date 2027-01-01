import Tridisk.Certificates.PinnedSliceReplayBLocalBlock

namespace Tridisk.Certificates

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem segment0 : pinnedSliceReplayBLocalBlock radialRawBRows05 1750 170 20 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem segment1 : pinnedSliceReplayBLocalBlock radialRawBRows05 1750 190 20 = true := by
  decide +kernel

theorem pinnedSliceReplayBClosed_48 : pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 1920 40 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hjv := List.mem_range.mp hj
  let i := 1920 + j
  change pinnedSliceReplayBJoinNat i = true
  have hlo : 1920 ≤ i := by dsimp [i]; omega
  have hhi : i < 1960 := by dsimp [i]; omega
  by_cases h0 : i < 1940
  · refine pinnedSliceReplayBLocalBlock_sound
      (pre := radialRawBRows00 ++ radialRawBRows01 ++ radialRawBRows02 ++ radialRawBRows03 ++ radialRawBRows04) (post := radialRawBRows06 ++ radialRawBRows07)
      (by simp only [radialRawBRows,List.append_assoc,List.nil_append,List.append_nil])
      (by norm_num [List.length_append,radialRawBRows00_length,radialRawBRows01_length,radialRawBRows02_length,radialRawBRows03_length,radialRawBRows04_length])
      (by simp only [radialRawBRows05_length]; omega) segment0 (by omega) (by omega)
  ·
    by_cases h1 : i < 1960
    · refine pinnedSliceReplayBLocalBlock_sound
        (pre := radialRawBRows00 ++ radialRawBRows01 ++ radialRawBRows02 ++ radialRawBRows03 ++ radialRawBRows04) (post := radialRawBRows06 ++ radialRawBRows07)
        (by simp only [radialRawBRows,List.append_assoc,List.nil_append,List.append_nil])
        (by norm_num [List.length_append,radialRawBRows00_length,radialRawBRows01_length,radialRawBRows02_length,radialRawBRows03_length,radialRawBRows04_length])
        (by simp only [radialRawBRows05_length]; omega) segment1 (by omega) (by omega)
    ·
      omega

end Tridisk.Certificates
