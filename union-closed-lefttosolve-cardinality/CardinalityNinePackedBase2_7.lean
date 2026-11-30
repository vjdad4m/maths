import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh2_28 : List ℕ := [511, 510, 509, 508, 506, 501]
private def packedData2_28 : PackedBoardData := ⟨some (508, [[15, 53, 58, 197, 202, 336], [13, 90, 170, 304], [14, 85, 165, 352], [21, 42, 79, 143, 271, 448], [26, 37], [69, 138, 31, 47], [74, 133], [261, 30, 106, 394, 176], [266, 29, 101, 389, 208], [45, 78, 149, 154, 298, 325, 112], [46, 77, 277, 282, 416], [141, 270, 293, 56], [142, 269, 330, 52], [28, 224], [44, 400], [76], [84, 168], [88, 164], [100, 152], [104, 148], [140], [196, 280], [200, 276], [268], [292], [296], [324], [328], [388], [392]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_28 : PackedResolved :=
  ⟨packedHigh2_28,packedData2_28,by decide +kernel⟩

private def packedHigh2_29 : List ℕ := [511, 510, 509, 506, 501, 463]
private def packedData2_29 : PackedBoardData := ⟨some (76, [[432, 181, 186, 309, 314, 389, 394], [176, 261], [304, 133], [436, 440, 496], [53, 58, 240, 388], [180, 312, 138], [184, 308, 266], [368, 392], [52, 448], [56], [112]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_29 : PackedResolved :=
  ⟨packedHigh2_29,packedData2_29,by decide +kernel⟩

private def packedHigh2_30 : List ℕ := [511, 510, 509, 508, 506, 501, 463]
private def packedData2_30 : PackedBoardData := ⟨some (28, [[448], [453, 456], [458, 452], [496, 196], [197, 202, 240], [325, 330, 368], [389, 394, 432], [69, 138, 304], [74, 133], [112, 261], [176, 266], [200], [324], [328], [388], [392]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_30 : PackedResolved :=
  ⟨packedHigh2_30,packedData2_30,by decide +kernel⟩

private def packedHigh2_31 : List ℕ := [511, 510, 509, 506, 501, 463, 319]
private def packedData2_31 : PackedBoardData := ⟨some (4, [[248, 496, 312, 456], [314], [458], [58, 202, 240], [56, 448], [200, 304], [266]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase2_31 : PackedResolved :=
  ⟨packedHigh2_31,packedData2_31,by decide +kernel⟩

end UnionClosedBoundary.NineMask
