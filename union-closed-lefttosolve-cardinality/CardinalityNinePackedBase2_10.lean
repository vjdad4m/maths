import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_40 : List ℕ := [511, 510, 509, 506, 501, 493, 477, 319]
private def packedData2_40 : PackedBoardData := ⟨some (12, [[496, 52, 200, 468, 484], [240, 21, 58, 229], [464, 56, 197, 244], [480, 37, 212, 248, 280], [208, 53, 296], [224, 213, 261], [304, 196, 472, 488], [448, 277, 312], [216, 228, 276], [232, 292], [293, 452], [308, 314], [309], [453, 456]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_40 : PackedResolved :=
  ⟨packedHigh2_40,packedData2_40,by decide +kernel⟩

private def packedHigh2_41 : List ℕ := [511, 510, 509, 506, 501, 493, 477, 445]
private def packedData2_41 : PackedBoardData := ⟨some (124, [[389, 408, 480], [133, 424, 464], [261, 432, 456], [388], [392, 405, 421, 453], [400, 397, 165, 325], [416, 141, 277], [448, 149, 269], [197, 293, 396, 176], [404, 13, 224], [420, 21, 200], [452, 37, 152], [69, 168], [140, 304], [148, 296], [164, 280], [196], [208, 268], [276], [292], [324], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_41 : PackedResolved :=
  ⟨packedHigh2_41,packedData2_41,by decide +kernel⟩

private def packedHigh2_42 : List ℕ := [511, 510, 509, 506, 502, 493, 477]
private def packedData2_42 : PackedBoardData := ⟨some (124, [[388, 434], [392, 178], [400, 397], [416, 141], [448, 269, 306], [396, 432], [404, 424, 13, 50], [408, 420], [452, 152], [456, 148], [464, 140], [480, 268], [164, 280], [168, 276], [176, 324], [196, 296], [200, 292], [208], [224], [304], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_42 : PackedResolved :=
  ⟨packedHigh2_42,packedData2_42,by decide +kernel⟩

private def packedHigh2_43 : List ℕ := [511, 510, 509, 508, 506, 502, 493, 477]
private def packedData2_43 : PackedBoardData := ⟨some (92, [[416, 13, 54, 186, 242], [434, 420, 45, 58, 182, 208, 440], [178, 424, 100, 141, 301, 310, 314, 404], [306, 480, 44, 408, 436], [432, 104, 173, 269, 428], [50, 388, 232, 496], [164, 114, 280], [168, 276, 397], [176, 268, 370], [224, 300], [292, 152, 488], [296, 148, 484], [304, 140], [352, 172], [392, 52], [400, 228, 360], [448, 56], [112, 452], [180, 200, 312, 356], [184, 196, 308], [240, 324], [328], [336, 396], [368, 456], [464]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_43 : PackedResolved :=
  ⟨packedHigh2_43,packedData2_43,by decide +kernel⟩

end UnionClosedBoundary.NineMask
