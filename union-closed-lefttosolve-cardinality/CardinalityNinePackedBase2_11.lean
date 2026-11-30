import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_44 : List ℕ := [511, 510, 509, 506, 502, 493, 477, 319]
private def packedData2_44 : PackedBoardData := ⟨some (12, [[242, 496, 306], [240, 54, 280], [464, 50, 228, 248], [480, 52, 216, 468], [208, 58, 292], [224, 276, 472], [304, 196, 488], [448, 56, 244], [200, 308, 484], [212, 232, 312], [296, 310], [314], [452], [456]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_44 : PackedResolved :=
  ⟨packedHigh2_44,packedData2_44,by decide +kernel⟩

private def packedHigh2_45 : List ℕ := [511, 510, 509, 506, 502, 493, 477, 445]
private def packedData2_45 : PackedBoardData := ⟨some (124, [[388], [392], [400, 397], [416, 141], [448, 269], [396, 432], [404, 424, 13], [408, 420], [452, 152], [456, 148], [464, 140], [480, 268], [164, 280], [168, 276], [176, 324], [196, 296], [200, 292], [208], [224], [304], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_45 : PackedResolved :=
  ⟨packedHigh2_45,packedData2_45,by decide +kernel⟩

end UnionClosedBoundary.NineMask
