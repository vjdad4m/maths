import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_56 : List ℕ := [511, 510, 509, 507, 502, 493, 475, 443]
private def packedData3_56 : PackedBoardData := ⟨some (24, [[484, 104, 244, 372, 400], [228, 41, 82, 364, 432, 456], [356, 50, 73, 236, 424, 464], [480, 105, 114], [100, 137, 178, 488, 496], [224, 109, 118, 265, 306], [352, 146, 169], [416, 108, 201, 210], [448, 116, 233, 242], [112, 297, 457], [168, 274, 329], [176, 328, 370, 466], [200, 304, 361, 425], [208, 296, 434], [232, 336, 393], [240, 338, 360], [368, 392], [402]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_56 : PackedResolved :=
  ⟨packedHigh3_56,packedData3_56,by decide +kernel⟩

end UnionClosedBoundary.NineMask
