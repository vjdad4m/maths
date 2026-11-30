import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_28 : List ℕ := [511, 510, 509, 507, 499, 491, 415]
private def packedData3_28 : PackedBoardData := ⟨some (43, [[400, 29, 97, 124, 158, 242, 248], [412, 496, 401, 26, 232, 376], [156, 240, 402, 265, 488], [284, 368, 145, 394], [408, 480, 113, 131], [28, 224, 147, 393, 410], [112, 385, 154, 157], [146, 352, 241, 281], [152, 98, 275, 285, 286, 369], [273, 30, 104, 370], [274, 120, 137, 226, 353], [280, 114, 225, 482], [386, 25, 360, 481], [392, 19, 354], [138, 403, 409], [153, 259], [266], [282, 387]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_28 : PackedResolved :=
  ⟨packedHigh3_28,packedData3_28,by decide +kernel⟩

private def packedHigh3_29 : List ℕ := [511, 510, 509, 507, 508, 499, 491, 415]
private def packedData3_29 : PackedBoardData := ⟨some (24, [[227, 355, 481, 482, 387], [99, 480, 137, 234, 241, 242], [225, 354, 11, 115, 361, 369], [226, 353, 19, 107, 233], [97, 386, 362, 370, 488, 496], [98, 385], [131, 352], [224, 259], [104, 139, 273], [105, 114, 138, 275], [106, 113, 146, 265], [112, 147, 266], [145, 232, 368, 394], [240, 274, 360, 393], [267, 400], [392, 403], [395, 401], [402]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_29 : PackedResolved :=
  ⟨packedHigh3_29,packedData3_29,by decide +kernel⟩

private def packedHigh3_30 : List ℕ := [511, 510, 509, 507, 506, 499, 491, 415]
private def packedData3_30 : PackedBoardData := ⟨some (10, [[241, 369, 481, 496, 401, 104], [113, 480, 28, 131, 233, 242, 248], [225, 368, 19, 121, 124, 156], [240, 353, 25, 115, 227], [97, 400, 29, 370, 376], [112, 385, 157, 284], [145, 352, 285, 412], [224, 273, 355, 361], [98, 137, 275], [99, 120, 146, 265], [105, 114, 147, 280], [152, 226, 259, 360], [153, 232, 386], [274, 393], [281, 354, 387], [392, 403], [402, 409], [408, 488], [482]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_30 : PackedResolved :=
  ⟨packedHigh3_30,packedData3_30,by decide +kernel⟩

private def packedHigh3_31 : List ℕ := [511, 510, 509, 507, 499, 491, 415, 127]
private def packedData3_31 : PackedBoardData := ⟨some (1, [[122, 124, 488, 496, 408], [410, 412, 30, 120], [482, 106, 394], [114, 402, 480, 28], [26], [98, 392], [104, 386], [112], [400]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_31 : PackedResolved :=
  ⟨packedHigh3_31,packedData3_31,by decide +kernel⟩

end UnionClosedBoundary.NineMask
