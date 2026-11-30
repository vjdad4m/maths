import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_48 : List ℕ := [511, 510, 509, 507, 506, 501, 491, 475]
private def packedData3_48 : PackedBoardData := ⟨some (120, [[385, 26, 53, 171, 203], [395, 401, 27, 52, 169, 298, 329], [139, 417, 81, 180, 282, 299, 309, 409], [267, 449, 49, 202, 408], [393, 42, 155, 177, 283, 308, 410], [394, 145, 43, 352, 425, 436], [11, 400, 181, 225], [137, 304, 330, 426], [138, 273, 331, 457], [161, 266, 337], [193, 154, 281, 424, 433], [265, 170, 208, 458], [289, 74, 153, 464], [321, 152], [392, 75, 209, 305], [416, 25, 465], [448, 41], [73, 176, 481], [97, 280], [168, 336], [200, 297, 432], [201, 296], [224], [328], [353, 456], [480]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_48 : PackedResolved :=
  ⟨packedHigh3_48,packedData3_48,by decide +kernel⟩

private def packedHigh3_49 : List ℕ := [511, 510, 509, 507, 505, 501, 491, 475]
private def packedData3_49 : PackedBoardData := ⟨some (89, [[416, 11, 53, 62, 186, 188, 234, 244], [426, 436, 417, 26, 171, 181, 232, 316, 440], [170, 180, 480, 265, 314, 410, 433], [298, 308, 161, 154, 395, 456], [394, 432, 41, 309, 362], [424, 52, 43, 193, 330], [42, 385, 240, 458, 488], [138, 289, 60, 464], [168, 116, 267, 305], [176, 266, 353, 372], [224, 58, 139, 273, 425], [296, 145, 202, 496], [304, 74, 169, 299], [352, 137, 282], [392, 49, 106], [400, 97], [448, 56], [104, 177, 393, 481], [112, 297, 401], [152, 225, 360], [184, 328], [200, 312], [208], [280, 449], [321, 408], [336], [368]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_49 : PackedResolved :=
  ⟨packedHigh3_49,packedData3_49,by decide +kernel⟩

private def packedHigh3_50 : List ℕ := [511, 510, 509, 507, 501, 491, 475, 319]
private def packedData3_50 : PackedBoardData := ⟨some (9, [[244, 496, 308, 26, 232, 472], [240, 42, 53, 218], [464, 52, 202, 225, 248, 488], [480, 49, 216, 234, 266], [208, 58, 289, 316], [224, 60, 273, 298], [304, 62, 193], [448, 56, 241], [200, 282, 305], [209, 280, 481], [296, 309], [312, 449, 458], [314, 456], [465]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_50 : PackedResolved :=
  ⟨packedHigh3_50,packedData3_50,by decide +kernel⟩

private def packedHigh3_51 : List ℕ := [511, 510, 509, 507, 501, 491, 475, 443]
private def packedData3_51 : PackedBoardData := ⟨some (121, [[394, 401, 480], [138, 417, 464], [266, 432, 449], [385, 410, 426, 458], [392], [400, 395, 170, 330], [416, 139, 282], [448, 154, 267], [202, 298, 393, 176], [408, 11, 224], [424, 26, 193], [456, 42, 145], [74, 161], [137, 304], [152, 289], [168, 273], [200], [208, 265], [280], [296], [321], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_51 : PackedResolved :=
  ⟨packedHigh3_51,packedData3_51,by decide +kernel⟩

end UnionClosedBoundary.NineMask
