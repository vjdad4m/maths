import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_40 : List ℕ := [511, 510, 509, 507, 505, 501, 491]
private def packedData3_40 : PackedBoardData := ⟨some (248, [[267, 277, 31, 286, 353], [11, 276, 417], [21, 266, 449], [265, 309, 341, 405, 30], [273, 299, 331, 395], [289, 283, 285, 75, 85, 394, 404], [321, 27, 53, 284, 298], [385, 29, 43, 282, 308], [139, 149, 281, 330, 340, 97], [297, 337, 26], [305, 329, 28], [393, 42, 81], [401, 41, 84], [25, 352], [49, 74], [52, 73], [137, 304], [138, 336], [145, 296], [148, 328], [161, 280], [193], [392], [400], [416], [448]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_40 : PackedResolved :=
  ⟨packedHigh3_40,packedData3_40,by decide +kernel⟩

private def packedHigh3_41 : List ℕ := [511, 510, 509, 507, 508, 505, 501, 491]
private def packedData3_41 : PackedBoardData := ⟨some (120, [[385, 26, 53, 157, 171, 203, 212, 285, 412], [395, 405, 417, 25, 158, 170, 180, 286, 299, 309, 410], [139, 149, 449, 30, 281, 330, 340, 432], [267, 277, 161, 31, 154, 213, 409, 456, 465], [393, 404, 27, 85, 177, 202, 298], [394, 401, 28, 43, 155, 181, 201, 283, 425], [11, 148, 225, 305, 424], [21, 138, 297, 331, 457], [137, 276, 353, 433], [145, 266, 308, 341, 468], [193, 29, 42, 408, 458], [265, 52, 209, 480], [273, 74, 156, 169, 426], [289, 75, 84, 153, 282], [321, 152], [392, 49, 436], [400, 41, 481], [416, 73, 284], [448], [81, 168], [97, 280], [176, 328], [200, 304], [208, 296], [224, 329], [336], [337], [352], [464]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_41 : PackedResolved :=
  ⟨packedHigh3_41,packedData3_41,by decide +kernel⟩

private def packedHigh3_42 : List ℕ := [511, 510, 509, 507, 501, 491, 415]
private def packedData3_42 : PackedBoardData := ⟨some (25, [[480, 234, 244], [224, 362, 372], [352, 394, 404], [481, 488, 496], [106, 116, 225, 392], [232, 353, 266], [240, 360, 138, 276], [368, 148], [97, 400], [104, 385], [112]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_42 : PackedResolved :=
  ⟨packedHigh3_42,packedData3_42,by decide +kernel⟩

private def packedHigh3_43 : List ℕ := [511, 510, 509, 507, 508, 501, 491, 415]
private def packedData3_43 : PackedBoardData := ⟨some (24, [[481, 104, 145, 369, 496], [225, 11, 116, 149, 234], [353, 21, 106, 233, 240, 392], [480, 105, 138, 241, 244], [97, 139, 148], [224, 107, 117, 265, 362, 372], [352, 137, 277], [385, 112, 361, 488], [113, 232, 266, 401], [267, 276, 360], [273, 394], [368, 393, 404], [395, 400], [405]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_43 : PackedResolved :=
  ⟨packedHigh3_43,packedData3_43,by decide +kernel⟩

end UnionClosedBoundary.NineMask
