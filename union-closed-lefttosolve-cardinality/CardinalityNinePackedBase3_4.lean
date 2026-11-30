import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_16 : List ℕ := [511, 510, 509, 507, 508, 499, 463]
private def packedData3_16 : PackedBoardData := ⟨some (72, [[179, 307, 433, 434, 387, 13, 58, 185, 188, 313, 316, 398, 440], [51, 432, 14, 61, 186, 193, 242], [177, 306, 11, 60, 115, 369], [178, 305, 15, 59, 62, 241, 392], [49, 386, 141, 271, 314], [50, 385, 142], [131, 304, 269], [176, 259, 143, 396], [56, 67, 270, 370], [57, 114, 138, 321, 496], [112, 137, 323], [113, 139, 184, 268, 449], [140, 195, 240], [194, 265, 368], [266, 397], [267, 312, 448], [322, 393], [394, 451], [395, 450]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_16 : PackedResolved :=
  ⟨packedHigh3_16,packedData3_16,by decide +kernel⟩

private def packedHigh3_17 : List ℕ := [511, 510, 509, 507, 506, 499, 463]
private def packedData3_17 : PackedBoardData := ⟨some (72, [[179, 307, 433, 434, 387, 13, 58, 185, 188, 313, 316, 398, 440], [51, 432, 14, 61, 186, 193, 242], [177, 306, 11, 60, 115, 369], [178, 305, 15, 59, 62, 241, 392], [49, 386, 141, 271, 314], [50, 385, 142], [131, 304, 269], [176, 259, 143, 396], [56, 67, 270, 370], [57, 114, 138, 321], [112, 137, 323], [113, 139, 184, 268, 449], [140, 195, 240], [194, 265, 368], [266, 397], [267, 312, 448], [322, 393, 496], [394, 451], [395, 450]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_17 : PackedResolved :=
  ⟨packedHigh3_17,packedData3_17,by decide +kernel⟩

private def packedHigh3_18 : List ℕ := [511, 510, 509, 507, 508, 506, 499, 463]
private def packedData3_18 : PackedBoardData := ⟨some (72, [[179, 307, 433, 434, 387, 13, 58, 185, 188, 313, 316, 398, 440], [51, 432, 14, 61, 186, 193, 242], [177, 306, 11, 60, 115, 369], [178, 305, 15, 59, 62, 241, 392], [49, 386, 141, 271, 314], [50, 385, 142], [131, 304, 269], [176, 259, 143, 396], [56, 67, 270, 370], [57, 114, 138, 321], [112, 137, 323], [113, 139, 184, 268, 449], [140, 195, 240], [194, 265, 368], [266, 397], [267, 312, 448], [322, 393, 496], [394, 451], [395, 450]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_18 : PackedResolved :=
  ⟨packedHigh3_18,packedData3_18,by decide +kernel⟩

private def packedHigh3_19 : List ℕ := [511, 510, 509, 507, 506, 505, 499, 463]
private def packedData3_19 : PackedBoardData := ⟨some (72, [[179, 307, 433, 434, 387, 13, 58, 185, 188, 313, 316, 398, 440], [51, 432, 14, 61, 186, 193, 242], [177, 306, 11, 60, 115, 369], [178, 305, 15, 59, 62, 241], [49, 386, 141, 271, 314], [50, 385, 142], [131, 304, 269], [176, 259, 143, 396], [56, 67, 270, 370], [57, 114, 138, 321], [112, 137, 323], [113, 139, 184, 268], [140, 195, 240], [194, 265, 368], [266, 397, 449], [267, 312, 448], [322, 393], [392, 451], [394], [395, 450], [496]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_19 : PackedResolved :=
  ⟨packedHigh3_19,packedData3_19,by decide +kernel⟩

end UnionClosedBoundary.NineMask
