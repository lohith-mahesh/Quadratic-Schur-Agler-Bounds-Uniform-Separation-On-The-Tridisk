import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part1
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part17
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part33
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part38
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part47
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part51
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part67
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part76
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part89
import Tridisk.FreeCoordinate.HistoricalMesh.Quarter320Part94
import Tridisk.FreeCoordinate.HistoricalMesh.CompactReplay

/-! Verified computation for quarter 320. The proposed hint tree is checked in independent pieces to bound kernel memory. -/
namespace Tridisk.FreeCoordinate.HistoricalMesh
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private def d320_32 : Hint := Hint.split 0 d320_33 d320_38
private theorem v320_32 : checkHint (⟨420,27⟩,⟨224,27⟩,⟨0,27⟩) d320_32 = true := acceptSplit (⟨420,27⟩,⟨224,27⟩,⟨0,27⟩) 0 d320_33 d320_38 v320_33 v320_38

private def d320_31 : Hint := Hint.split 2 d320_32 d320_47
private theorem v320_31 : checkHint (⟨420,27⟩,⟨224,27⟩,⟨0,55⟩) d320_31 = true := acceptSplit (⟨420,27⟩,⟨224,27⟩,⟨0,55⟩) 2 d320_32 d320_47 v320_32 v320_47

private def d320_66 : Hint := Hint.split 0 d320_67 d320_76
private theorem v320_66 : checkHint (⟨420,27⟩,⟨252,27⟩,⟨28,27⟩) d320_66 = true := acceptSplit (⟨420,27⟩,⟨252,27⟩,⟨28,27⟩) 0 d320_67 d320_76 v320_67 v320_76

private def d320_50 : Hint := Hint.split 2 d320_51 d320_66
private theorem v320_50 : checkHint (⟨420,27⟩,⟨252,27⟩,⟨0,55⟩) d320_50 = true := acceptSplit (⟨420,27⟩,⟨252,27⟩,⟨0,55⟩) 2 d320_51 d320_66 v320_51 v320_66

private def d320_30 : Hint := Hint.split 1 d320_31 d320_50
private theorem v320_30 : checkHint (⟨420,27⟩,⟨224,55⟩,⟨0,55⟩) d320_30 = true := acceptSplit (⟨420,27⟩,⟨224,55⟩,⟨0,55⟩) 1 d320_31 d320_50 v320_31 v320_50

private def d320_16 : Hint := Hint.split 0 d320_17 d320_30
private theorem v320_16 : checkHint (⟨392,55⟩,⟨224,55⟩,⟨0,55⟩) d320_16 = true := acceptSplit (⟨392,55⟩,⟨224,55⟩,⟨0,55⟩) 0 d320_17 d320_30 v320_17 v320_30

private def d320_15 : Hint := Hint.split 2 d320_16 d320_89
private theorem v320_15 : checkHint (⟨392,55⟩,⟨224,55⟩,⟨0,111⟩) d320_15 = true := acceptSplit (⟨392,55⟩,⟨224,55⟩,⟨0,111⟩) 2 d320_16 d320_89 v320_16 v320_89

private def d320_14 : Hint := Hint.split 1 d320_15 d320_94
private theorem v320_14 : checkHint (⟨392,55⟩,⟨224,111⟩,⟨0,111⟩) d320_14 = true := acceptSplit (⟨392,55⟩,⟨224,111⟩,⟨0,111⟩) 1 d320_15 d320_94 v320_15 v320_94

private def d320_0 : Hint := Hint.split 0 d320_1 d320_14
private theorem v320_0 : checkHint (⟨336,111⟩,⟨224,111⟩,⟨0,111⟩) d320_0 = true := acceptSplit (⟨336,111⟩,⟨224,111⟩,⟨0,111⟩) 0 d320_1 d320_14 v320_1 v320_14

def data320 : Hint := d320_0
theorem accepted320 : checkHint (qua 3 2 0) data320 = true := v320_0
#print axioms accepted320
end Tridisk.FreeCoordinate.HistoricalMesh
