import Tridisk.Certificates.PinnedSliceReplayHeaders
import Tridisk.Certificates.PinnedSliceRadialData
import Tridisk.Certificates.PinnedSlicePolygonHeaders
import Tridisk.Certificates.PinnedSliceReplayJoin
import Tridisk.Certificates.PinnedSliceNumericalBlocks

/-! Cross-check the exact rational endpoints of the independently
generated tables before combining their proofs. -/

namespace Tridisk.Certificates

def pinnedSliceLinkedM (i : Fin 250) : RadialRawM :=
  radialRawMRows[i.val]'(by simpa only [radialRawMRows_length] using i.isLt)

def pinnedSliceLinkedB (i : Fin 2719) : RadialRawB :=
  radialRawBRows[i.val]'(by simpa only [radialRawBRows_length] using i.isLt)

theorem pinnedSliceLinkedM_checked (i : Fin 250) : (pinnedSliceLinkedM i).cell.check = true :=
  radialRawMRows_get_checked i.val (by simpa only [radialRawMRows_length] using i.isLt)

theorem pinnedSliceLinkedB_checked (i : Fin 2719) : (pinnedSliceLinkedB i).cell.check = true :=
  radialRawBRows_get_checked i.val (by simpa only [radialRawBRows_length] using i.isLt)

def pinnedSliceReplayMJoin (i : Fin 250) : Bool :=
  let R := pinnedSliceReplayCapRow i
  let M := pinnedSliceLinkedM i
  decide (R.1=M.a.asRat ∧ R.2=M.cap.asRat)

def pinnedSliceReplayBJoin (i : Fin 2719) : Bool :=
  let R := pinnedSliceReplayLeafHeader i
  let B := pinnedSliceLinkedB i
  decide (R.box.aLo=B.a.asRat ∧ R.box.mHi=B.m.asRat ∧ R.beta=B.beta.asRat)

def pinnedSliceReplayMJoinNat (i : ℕ) : Bool :=
  if hi : i < 250 then pinnedSliceReplayMJoin ⟨i,hi⟩ else true

def pinnedSliceReplayBJoinNat (i : ℕ) : Bool :=
  if hi : i < 2719 then pinnedSliceReplayBJoin ⟨i,hi⟩ else true

theorem pinnedSliceReplayMJoin_sound (i : Fin 250) (h : pinnedSliceReplayMJoinNat i.val = true) :
    (pinnedSliceReplayCapRow i).1 = (pinnedSliceLinkedM i).a.asRat ∧
    (pinnedSliceReplayCapRow i).2 = (pinnedSliceLinkedM i).cap.asRat := by
  rw [pinnedSliceReplayMJoinNat,dif_pos i.isLt] at h
  exact of_decide_eq_true h

theorem pinnedSliceReplayBJoin_sound (i : Fin 2719) (h : pinnedSliceReplayBJoinNat i.val = true) :
    (pinnedSliceReplayLeafBox i).aLo = (pinnedSliceLinkedB i).a.asRat ∧
    (pinnedSliceReplayLeafBox i).mHi = (pinnedSliceLinkedB i).m.asRat ∧
    (pinnedSliceReplayLeafHeader i).beta = (pinnedSliceLinkedB i).beta.asRat := by
  rw [pinnedSliceReplayBJoinNat,dif_pos i.isLt] at h
  exact of_decide_eq_true h

end Tridisk.Certificates
