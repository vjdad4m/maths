import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk455 : SeptSexticBoard := ⟨true, none, (123, [[388], [389, 26, 430, 438, 444], [390, 25, 429, 437], [452, 29, 410, 425], [385, 30, 476], [386, 45, 413], [448, 46, 414], [391, 412, 41, 434], [428, 453, 49, 472, 500], [436, 454, 42, 492], [387, 28, 488], [408, 7], [424, 69], [432, 70], [449, 44], [450, 52, 409], [50, 451], [53, 426, 496], [54, 433], [56], [60], [67], [71], [88], [92, 440], [104], [108], [112], [116]]), fun _ => (0,[])⟩

private def mk399 : SeptSexticBoard := ⟨true, none, (65, [[398, 82, 476, 484], [390, 88, 490, 492], [394, 84, 486, 498], [396, 86, 474, 482], [14, 464], [386, 92, 500, 504], [388, 90], [392, 94, 470], [7, 466], [11, 472], [13, 468, 488], [15], [98, 389], [100, 387], [102, 385], [104, 395], [106, 393, 496], [108, 397], [110, 480], [112], [114], [116], [118], [120], [122], [124], [126], [391]]), fun _ => (0,[])⟩

private def mk95 : SeptSexticBoard := ⟨false, none, (95, [[416, 7, 57, 106, 116], [417, 422, 426, 428, 434, 436, 440, 482, 484, 488, 496], [418, 421, 425, 433, 481, 396, 464, 52, 11, 391, 403, 405, 409, 453], [420, 419, 393, 402, 42, 21, 398, 412, 454], [424, 387, 404, 37, 26, 397, 457, 460, 465], [432, 389, 394, 35, 28, 406, 466], [480, 390, 401, 41, 54, 395, 410], [385, 38, 88, 458, 468], [386, 44, 51], [388, 49, 46], [392, 50, 45], [400, 97, 14, 451], [448, 56, 39], [408, 449, 98, 13], [450, 100, 19, 472], [452, 104, 22], [456, 112, 43], [25, 99, 108], [53, 58, 67], [60, 69, 114], [70, 105], [73, 102], [74, 101], [76, 113], [81], [82], [84], [120]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨true, none, (127, [[448], [449, 14], [450, 13], [452, 11], [456, 7], [464, 35], [480, 19], [451, 460, 496, 21], [453, 458, 22], [454, 457, 26], [465, 482, 37], [466, 481, 25], [468, 488, 38], [472, 484, 41], [28], [42], [44], [49], [50], [52], [56], [67], [69], [70], [73], [74], [76], [81], [82], [84], [88], [97], [98], [100], [104], [112]]), fun _ => (0,[])⟩

def septSextic6_0Data : ℕ → SeptSexticBoard
  | 455 => mk455
  | 399 => mk399
  | 95 => mk95
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt455 : septSexticCheckedAt 6 0 455 (septSextic6_0Data 455) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 6 0 399 (septSextic6_0Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt95 : septSexticCheckedAt 6 0 95 (septSextic6_0Data 95) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 6 0 63 (septSextic6_0Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic6_0 : SeptSexticChecked 6 0 septSextic6_0Data := by
  have eq : firstSexticAnchors 6 0 = [455, 399, 95, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact certAt455
  · exact certAt399
  · exact certAt95
  · exact certAt63

end UnionClosedBoundary.NineMask
