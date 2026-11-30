import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_8 : List ℕ := [511, 510, 509, 505, 487, 415]
private def packedData2_8 : PackedBoardData := ⟨some (5, [[248, 376, 408, 480, 124], [120, 30, 102, 153, 225, 388], [152, 352, 121, 230], [224, 280, 158, 390], [25, 100, 286, 412], [28, 97, 358, 484], [134, 284, 356], [156, 228, 262], [281, 353], [385], [409], [481]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_8 : PackedResolved :=
  ⟨packedHigh2_8,packedData2_8,by decide +kernel⟩

private def packedHigh2_9 : List ℕ := [511, 510, 509, 508, 505, 487, 415]
private def packedData2_9 : PackedBoardData := ⟨some (5, [[248, 376, 408, 480], [120, 30, 102, 153, 225], [152, 352, 121, 124, 230], [224, 280, 158, 390], [25, 100, 286], [28, 97, 358], [134, 284, 356], [156, 228, 262], [281, 353, 388], [385, 412], [409], [481, 484]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_9 : PackedResolved :=
  ⟨packedHigh2_9,packedData2_9,by decide +kernel⟩

private def packedHigh2_10 : List ℕ := [511, 510, 509, 505, 487, 415, 127]
private def packedData2_10 : PackedBoardData := ⟨some (1, [[124, 412, 484], [30, 102, 120, 388], [390, 408, 480], [28], [100]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_10 : PackedResolved :=
  ⟨packedHigh2_10,packedData2_10,by decide +kernel⟩

private def packedHigh2_11 : List ℕ := [511, 510, 509, 508, 505, 487, 415, 127]
private def packedData2_11 : PackedBoardData := ⟨some (4, [[121], [409], [481], [120, 408, 480], [25], [97], [385]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_11 : PackedResolved :=
  ⟨packedHigh2_11,packedData2_11,by decide +kernel⟩

end UnionClosedBoundary.NineMask
