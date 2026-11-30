import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_36 : List ℕ := [511, 510, 509, 508, 506, 501, 493, 415]
private def packedData2_36 : PackedBoardData := ⟨some (12, [[496, 100, 152, 376, 488], [240, 21, 122, 154, 229], [368, 26, 101, 232, 244, 388], [480, 116, 133, 248, 280], [112, 149, 392], [224, 117, 261, 372], [352, 148, 282], [400, 104, 484], [120, 228, 276, 357], [277, 356], [360, 408], [389], [404, 410], [405]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_36 : PackedResolved :=
  ⟨packedHigh2_36,packedData2_36,by decide +kernel⟩

private def packedHigh2_37 : List ℕ := [511, 510, 509, 506, 501, 493, 415, 127]
private def packedData2_37 : PackedBoardData := ⟨some (4, [[122], [410], [488, 496, 120, 408], [480], [26], [104, 400], [112, 392]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_37 : PackedResolved :=
  ⟨packedHigh2_37,packedData2_37,by decide +kernel⟩

private def packedHigh2_38 : List ℕ := [511, 510, 509, 506, 501, 493, 477]
private def packedData2_38 : PackedBoardData := ⟨some (220, [[293, 314, 360, 432], [37, 58, 368, 424], [261, 312, 480], [292], [296, 309, 357, 421], [304, 301, 101, 389], [352, 45, 277], [416, 53, 269], [165, 300, 325, 112], [308, 13, 224], [356, 21, 168], [420, 56, 69], [44, 336], [52, 328], [100, 280], [104, 133], [164], [176, 268], [276], [324], [388], [392], [400], [448]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_38 : PackedResolved :=
  ⟨packedHigh2_38,packedData2_38,by decide +kernel⟩

private def packedHigh2_39 : List ℕ := [511, 510, 509, 508, 506, 501, 493, 477]
private def packedData2_39 : PackedBoardData := ⟨some (92, [[416, 13, 58, 181, 229], [421, 424, 21, 173, 186, 228, 436], [165, 432, 104, 269, 309, 314, 428], [293, 480, 56, 197, 396], [389, 168, 53, 301, 336], [420, 45, 112, 149, 325], [37, 392, 240, 484], [133, 296, 357], [164, 277, 312, 397], [176, 261, 360], [224, 141, 276, 440], [292, 152, 405], [304, 69, 172, 456], [352, 140, 453], [388, 101, 184, 368], [400, 44, 488], [448, 52], [100, 280, 496], [148, 232, 300], [180, 200, 356], [196, 308, 408], [208, 268], [324], [328, 404], [452], [464]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_39 : PackedResolved :=
  ⟨packedHigh2_39,packedData2_39,by decide +kernel⟩

end UnionClosedBoundary.NineMask
