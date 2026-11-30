import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_44 : List ℕ := [511, 510, 509, 507, 505, 501, 491, 415]
private def packedData3_44 : PackedBoardData := ⟨some (9, [[244, 372, 496, 404, 26, 124, 232, 376], [116, 480, 106, 145, 248, 282], [240, 276, 117, 122, 138, 360], [368, 148, 225, 234, 488], [112, 30, 149, 392], [224, 21, 154, 362], [352, 28, 241, 401], [400, 97, 158, 286], [104, 156, 273, 394], [113, 152, 277], [120, 266, 353], [280, 369], [284, 385, 410], [405, 408], [412], [481]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_44 : PackedResolved :=
  ⟨packedHigh3_44,packedData3_44,by decide +kernel⟩

private def packedHigh3_45 : List ℕ := [511, 510, 509, 507, 501, 491, 415, 127]
private def packedData3_45 : PackedBoardData := ⟨some (1, [[122, 124, 488, 496, 408], [410, 412, 30, 120], [106, 116, 480], [394, 404, 104], [26], [28], [112, 392], [400]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_45 : PackedResolved :=
  ⟨packedHigh3_45,packedData3_45,by decide +kernel⟩

private def packedHigh3_46 : List ℕ := [511, 510, 509, 507, 501, 491, 475]
private def packedData3_46 : PackedBoardData := ⟨some (121, [[394, 436, 401, 480], [138, 180, 417, 464], [266, 308, 145], [385, 410, 426, 458], [392, 52], [400, 395, 170, 330], [416, 139, 282], [448, 154, 267], [202, 298, 393, 432], [408, 449, 11], [424, 26, 193], [456, 42, 273], [74, 161], [137, 304], [152, 289], [168, 321], [176, 265], [200], [208, 296], [224, 280], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_46 : PackedResolved :=
  ⟨packedHigh3_46,packedData3_46,by decide +kernel⟩

private def packedHigh3_47 : List ℕ := [511, 510, 509, 507, 508, 501, 491, 475]
private def packedData3_47 : PackedBoardData := ⟨some (120, [[385, 26, 53, 171, 203], [395, 401, 27, 52, 169, 298, 329], [139, 417, 81, 180, 282, 299, 309, 409], [267, 449, 49, 202, 408], [393, 42, 155, 177, 283, 308, 410], [394, 145, 43, 352, 425, 436], [11, 400, 181, 225], [137, 304, 330, 426], [138, 273, 331, 457], [161, 266, 337], [193, 154, 281, 424, 433], [265, 170, 208, 458], [289, 74, 153, 464], [321, 152], [392, 75, 209, 305], [416, 25, 465], [448, 41], [73, 176, 481], [97, 280], [168, 336], [200, 297, 432], [201, 296], [224], [328], [353, 456], [480]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_47 : PackedResolved :=
  ⟨packedHigh3_47,packedData3_47,by decide +kernel⟩

end UnionClosedBoundary.NineMask
