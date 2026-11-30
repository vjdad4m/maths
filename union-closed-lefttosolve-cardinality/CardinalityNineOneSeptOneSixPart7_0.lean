import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk399 : SeptSexticBoard := ⟨true, none, (63, [[464, 7, 483, 485, 486], [480, 11, 467, 473, 474], [385, 86, 476, 500], [386, 85, 497], [388, 83, 498], [392, 99], [465, 482, 396, 90, 470], [466, 481, 52, 391, 469], [468, 488, 387, 89], [472, 484, 13, 433, 489], [496, 389, 92, 492], [390, 81, 440], [393, 82, 436, 504], [394, 84], [432, 14, 490], [88, 395, 434], [97, 397], [98, 398], [100], [104], [112], [49], [50], [56], [101], [102], [105], [106], [108], [113], [114], [116], [120]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨false, none, (63, [[448, 7, 89, 106, 116], [449, 454, 458, 460, 466, 468, 472, 482, 484, 488, 496], [450, 453, 457, 465, 481, 396, 432, 84, 11, 391, 403, 405, 409, 421], [452, 451, 393, 402, 74, 21, 398, 419, 422], [456, 387, 404, 69, 26, 397, 425, 428, 433], [464, 389, 394, 67, 28, 406, 434], [480, 390, 401, 73, 50, 395, 410, 412, 426, 440], [385, 70, 56, 436], [386, 76, 49], [388, 81, 42], [392, 82, 37], [400, 97, 14], [416, 88, 71], [408, 417, 98, 13], [418, 100, 19], [420, 104, 22], [424, 112, 75], [25, 78, 99], [35, 77, 86, 120], [38, 83, 92, 105], [41, 85, 90, 102], [44, 113], [52], [101, 114], [108]]), fun _ => (0,[])⟩

def septSextic7_0Data : ℕ → SeptSexticBoard
  | 399 => mk399
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 7 0 399 (septSextic7_0Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 7 0 63 (septSextic7_0Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic7_0 : SeptSexticChecked 7 0 septSextic7_0Data := by
  have eq : firstSexticAnchors 7 0 = [399, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact certAt399
  · exact certAt63

end UnionClosedBoundary.NineMask
