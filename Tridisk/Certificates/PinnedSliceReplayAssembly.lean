import Tridisk.Certificates.PinnedSliceReplayLinkedRows
import Tridisk.Certificates.PinnedSlicePolygonHeaderCheck

/-! Join the checked radial rows to the exact rectangle forest and
verified polygon headers. The closed numerical checks are supplied as
separate kernel theorems. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- Assemble exact rows once their computed headers and the forest have
been checked, using the independently verified polygon certificates. -/
noncomputable def pinnedSliceReplayCertificate
    (P : Fin 2719 → PinnedPolygonCertificate)
    (pHeader : ∀ i, pinnedPolygonHeaderAt i = ⟨(P i).polygon,(P i).cap⟩)
    (mJoin : ∀ i : Fin 250, pinnedSliceReplayMJoinNat i.val = true)
    (bJoin : ∀ i : Fin 2719, pinnedSliceReplayBJoinNat i.val = true)
    (polygonJoin : ∀ i : Fin 2719, pinnedSliceReplayPolygonHeaderOK i.val = true)
    (forestOK : ∀ i j, (pinnedSliceReplayRoot i j).check (11899/50000) replayCapCheck
      replayLeafCheck (pinnedSliceRootRectangle i j)=true) :
    PinnedSliceCompleteCertificate := by
  apply pinnedSliceCompleteCertificate_of_indexed replayCapCheck replayLeafCheck
    pinnedSliceReplayRoot pinnedSliceLinkedM pinnedSliceLinkedB pinnedSliceReplayLeafBox
    P pinnedSliceLinkedM_checked pinnedSliceLinkedB_checked
  · intro a cap h
    obtain ⟨i,_,ha,hc⟩ := replayCapCheck_sound a cap h
    obtain ⟨ha',hc'⟩ := pinnedSliceReplayMJoin_sound i (mJoin i)
    exact ⟨i,ha.trans ha',hc.trans hc'⟩
  · exact replayLeafCheck_sound
  · intro i
    obtain ⟨ha,hm,_⟩ := pinnedSliceReplayBJoin_sound i (bJoin i)
    exact ⟨ha,hm⟩
  · intro i
    obtain ⟨_,_,hb⟩ := pinnedSliceReplayBJoin_sound i (bJoin i)
    have hh := pinnedSliceReplayPolygonHeaderOK_sound i (polygonJoin i)
    rw [pHeader i,hb] at hh
    exact hh
  · exact forestOK

end Tridisk.Certificates
