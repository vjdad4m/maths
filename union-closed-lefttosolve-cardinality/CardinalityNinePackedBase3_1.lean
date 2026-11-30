import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_4 : List ℕ := [511, 510, 509, 507, 508, 506, 505, 487]
private def packedData3_4 : PackedBoardData := ⟨some (224, [[31, 283, 285, 286, 263, 59, 61, 62, 91, 93, 94, 155, 157, 158, 313, 314, 316, 345, 346, 348, 409, 410, 412], [27, 284, 295, 327, 391], [29, 282, 39, 323, 389], [30, 281, 71, 291, 390], [7, 280], [25, 262], [26, 261], [28, 259], [57, 90, 135, 156, 293, 326], [58, 89, 294, 325, 387, 408], [60, 153, 344, 35, 388], [92, 154, 312, 37, 322], [38, 88, 385], [56, 67], [69, 152, 290], [70, 289], [131, 292], [133], [134, 321], [324], [386]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_4 : PackedResolved :=
  ⟨packedHigh3_4,packedData3_4,by decide +kernel⟩

private def packedHigh3_5 : List ℕ := [511, 510, 509, 507, 487, 415]
private def packedData3_5 : PackedBoardData := ⟨some (47, [[408, 480, 248, 376], [152, 352, 387], [224, 280, 389], [385, 410, 412, 120], [386, 409, 481], [388, 482, 154, 225], [484, 156, 226, 390], [153, 228, 284, 353], [281, 354, 131], [282, 356, 134], [25, 98], [26, 97], [28, 259], [100], [133], [261], [262]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_5 : PackedResolved :=
  ⟨packedHigh3_5,packedData3_5,by decide +kernel⟩

private def packedHigh3_6 : List ℕ := [511, 510, 509, 507, 508, 487, 415]
private def packedData3_6 : PackedBoardData := ⟨some (47, [[408, 480, 248, 376], [152, 352, 387], [224, 280, 389], [385, 410, 412], [386, 409, 481, 120], [388, 482, 154, 225], [484, 226, 353, 133], [153, 228, 261], [156, 281, 97, 262], [282, 354, 390], [284, 356, 134], [25, 98], [26, 100], [28, 131], [259]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_6 : PackedResolved :=
  ⟨packedHigh3_6,packedData3_6,by decide +kernel⟩

private def packedHigh3_7 : List ℕ := [511, 510, 509, 507, 508, 506, 487, 415]
private def packedData3_7 : PackedBoardData := ⟨some (46, [[385, 26, 99, 121, 157, 228, 248], [409, 481, 387], [153, 225, 389], [281, 353, 131, 120], [408, 480, 133], [25, 224, 135], [97, 152, 262, 283, 285, 376], [259, 28, 101, 155, 226], [261, 27, 98, 156, 229], [280, 7, 354, 357], [352, 29, 134, 227], [386, 100, 284, 355], [388, 154], [263, 282, 356], [390, 410, 412], [391], [482, 484]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_7 : PackedResolved :=
  ⟨packedHigh3_7,packedData3_7,by decide +kernel⟩

end UnionClosedBoundary.NineMask
