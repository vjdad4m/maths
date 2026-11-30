import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh4_8 : List ℕ := [511, 510, 509, 507, 503, 491, 471]
private def packedData4_8 : PackedBoardData := ⟨some (241, [[278, 298, 62, 316, 323], [22, 296, 387], [42, 276, 450], [259, 310, 314, 342, 362, 60], [274, 299, 426, 106], [290, 279, 406, 86], [322, 23, 43, 308, 424], [386, 54, 277, 297], [58, 150, 275, 340, 354], [170, 291, 312, 338, 404], [306, 360, 21, 194], [402, 35, 84], [418, 19, 104], [41, 82], [50, 321], [52, 67], [56, 131], [98, 148], [146, 289], [162, 273], [168, 336], [304], [352], [385], [400], [416], [448]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase4_8 : PackedResolved :=
  ⟨packedHigh4_8,packedData4_8,by decide +kernel⟩

end UnionClosedBoundary.NineMask
