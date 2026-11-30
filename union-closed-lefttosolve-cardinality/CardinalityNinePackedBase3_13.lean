import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask

private def packedHigh3_52 : List ℕ := [511, 510, 509, 507, 501, 493, 475, 443]
private def packedData3_52 : PackedBoardData := ⟨some (121, [[385, 410], [392, 484], [400, 228], [416, 154], [448, 282], [356, 408, 417], [393, 432, 26], [401, 424], [449, 100, 152], [456, 145], [464, 137], [480, 265], [161, 280], [168, 273], [176, 321], [193, 296], [200, 289], [208], [224], [304], [328], [336], [352]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_52 : PackedResolved :=
  ⟨packedHigh3_52,packedData3_52,by decide +kernel⟩

private def packedHigh3_53 : List ℕ := [511, 510, 509, 507, 502, 493, 475]
private def packedData3_53 : PackedBoardData := ⟨some (56, [[448], [457, 464], [466, 456], [484, 200], [201, 210, 228], [329, 338, 356], [393, 402, 420], [480, 73, 146], [82, 137, 292], [100, 265], [164, 274], [208], [224], [328], [336], [352], [392], [400], [416]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_53 : PackedResolved :=
  ⟨packedHigh3_53,packedData3_53,by decide +kernel⟩

private def packedHigh3_54 : List ℕ := [511, 510, 509, 507, 508, 502, 493, 475]
private def packedData3_54 : PackedBoardData := ⟨some (56, [[448], [457, 464], [466, 456], [484, 200], [201, 210, 228], [329, 338, 356], [393, 402, 420], [480, 73, 146], [82, 137, 292], [100, 265], [164, 274], [208], [224], [328], [336], [352], [392], [400], [416]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_54 : PackedResolved :=
  ⟨packedHigh3_54,packedData3_54,by decide +kernel⟩

private def packedHigh3_55 : List ℕ := [511, 510, 509, 507, 502, 493, 475, 319]
private def packedData3_55 : PackedBoardData := ⟨some (24, [[484, 44, 208, 488], [228, 41, 54, 210], [480, 50, 201, 236, 244], [224, 45, 308], [292, 200, 496], [448, 52, 233, 242], [232, 265, 306, 464], [240, 274, 297, 456], [296, 310], [300], [301, 304], [457], [466]]),[],[]⟩
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
def packedBase3_55 : PackedResolved :=
  ⟨packedHigh3_55,packedData3_55,by decide +kernel⟩

end UnionClosedBoundary.NineMask
