import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_32 : List ℕ := [511, 510, 509, 508, 506, 501, 463, 319]
private def packedData2_32 : PackedBoardData := ⟨some (4, [[248, 496, 312, 456], [314], [458], [58, 202, 240], [56, 448], [200, 304], [266]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_32 : PackedResolved :=
  ⟨packedHigh2_32,packedData2_32,by decide +kernel⟩

private def packedHigh2_33 : List ℕ := [511, 510, 509, 506, 501, 493]
private def packedData2_33 : PackedBoardData := ⟨some (252, [[261, 282, 31, 104, 432], [269, 26, 352, 53, 197, 341, 404], [277, 296, 30, 77, 165, 208, 397, 410], [293, 280, 85, 141, 224, 453], [325, 304, 29, 90, 286, 301, 396, 405], [389, 328, 45, 58, 285, 308, 357], [13, 336, 154, 309, 314, 420], [21, 392, 333, 346, 356], [37, 400, 332], [69, 416, 284], [133, 56, 340, 456], [268, 101, 149, 421], [276, 168], [292, 88], [324, 152], [388, 112], [448, 28], [44, 344, 452], [52, 200], [76, 176], [84, 300, 408, 480], [100, 312, 464], [140, 360], [148, 368, 424], [164], [196]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_33 : PackedResolved :=
  ⟨packedHigh2_33,packedData2_33,by decide +kernel⟩

private def packedHigh2_34 : List ℕ := [511, 510, 509, 508, 506, 501, 493]
private def packedData2_34 : PackedBoardData := ⟨some (124, [[389, 410, 424, 464], [133, 154, 432, 456], [261, 282, 168], [388, 26], [392, 405, 421, 453], [400, 397, 165, 325], [416, 141, 277], [448, 149, 269], [197, 293, 396, 480], [404, 13, 224], [408, 420, 21], [452, 37, 152], [69, 176], [140, 304], [148, 296], [164, 280], [196], [200, 276], [208, 268], [292], [324], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_34 : PackedResolved :=
  ⟨packedHigh2_34,packedData2_34,by decide +kernel⟩

private def packedHigh2_35 : List ℕ := [511, 510, 509, 506, 501, 493, 415]
private def packedData2_35 : PackedBoardData := ⟨some (28, [[480, 229, 357, 389], [224, 261], [352, 133], [484, 488, 496], [101, 232, 368, 388], [228, 360, 400], [240, 356, 392], [100], [104], [112]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_35 : PackedResolved :=
  ⟨packedHigh2_35,packedData2_35,by decide +kernel⟩

end UnionClosedBoundary.NineMask
