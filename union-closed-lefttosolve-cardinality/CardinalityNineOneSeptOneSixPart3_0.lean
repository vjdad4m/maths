import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk504 : SeptSexticBoard := ⟨false, none, (121, [[390, 395, 397, 403, 405, 419, 421, 451, 453, 15, 54, 408], [391, 398, 406, 422, 454, 23, 46, 424], [387, 14, 432], [389, 22, 456], [7, 392], [38, 400], [70, 416], [448, 30, 39], [71, 464], [78, 480, 19], [86, 11], [102, 13], [21], [35], [37], [67], [69]]), fun _ => (0,[])⟩

private def mk441 : SeptSexticBoard := ⟨true, none, (88, [[417, 455, 486, 103], [385, 102], [416, 71], [483, 485, 425, 454], [433, 451, 484], [453, 482, 41], [99, 393], [101, 401], [424, 67], [432, 69], [450, 49], [452], [70], [98], [100], [392], [400]]), fun _ => (0,[])⟩

private def mk411 : SeptSexticBoard := ⟨true, none, (41, [[402, 486, 500, 118], [386, 116], [400, 102], [498, 403, 484], [410, 482], [496, 387], [114, 394], [401, 98], [408, 100], [480, 19], [26], [112], [385], [392]]), fun _ => (0,[])⟩

private def dataFor123 : ℕ → SeptFiveWitness
  | 440 => (8, [[87, 103, 115, 117, 118, 451, 453, 454, 432], [71, 400], [83, 101, 416], [85, 99], [86], [102], [67], [69], [70]])
  | 412 => (8, [[103, 115, 117, 118, 481, 482, 404], [99, 388], [101, 114, 400], [102, 113], [97], [98]])
  | 124 => (8, [[55, 87, 103, 115, 391, 403, 405, 406, 419, 421, 422, 433, 434, 451, 453, 454, 465, 466, 481, 482, 116], [23, 99, 387], [39, 83, 389, 402], [51, 71, 390, 401], [417, 450, 7, 112], [418, 449, 19, 100], [35, 84], [52, 67], [385], [386]])
  | 409 => (1, [[110, 118, 122, 124], [482, 484, 102, 392], [106, 116, 408], [108, 114, 400], [98], [100]])
  | 121 => (26, [[421, 453, 484, 97, 391, 397, 405, 419, 422, 428, 436, 451, 454, 460, 468, 482], [389, 103, 105, 418], [420, 39, 113, 387], [452, 71, 41], [388, 99], [102, 390, 49], [396, 450, 7, 104], [404, 35], [38, 73], [67], [70], [81, 386], [98], [112]])
  | 397 => (1, [[118, 122, 124, 496], [114, 388], [116, 396], [120, 392], [112]])
  | 61 => (8, [[87, 103, 115, 118, 451, 453, 454, 465, 466, 468, 481, 482, 484, 496, 53], [71, 114, 449], [83, 102, 450], [86, 99, 452], [464, 21, 98], [480, 37, 82], [49, 70], [52, 67], [448]])
  | 395 => (1, [[118, 122, 124, 496], [114, 394], [116, 386], [120, 392], [112]])
  | 59 => (56, [[451, 453, 454, 71, 457, 458, 460, 465, 466, 468, 481, 482, 484], [449, 70], [450, 69], [452, 67], [448, 79, 87, 103], [75, 85, 102, 456], [77, 83, 464], [78, 99, 480], [86, 101, 11], [19, 76], [35, 84], [73], [74], [81], [82], [97], [98], [100]])
  | 391 => (1, [[122, 124], [120, 386], [390], [388]])
  | 31 => (8, [[103, 115, 117, 118, 481, 482, 484, 496, 23], [99, 116, 480], [101, 114], [102, 113], [7, 112], [19, 100], [21, 98], [22, 97]])
  | _ => (0,[])
private def mk123 : SeptSexticBoard := ⟨false, some [], (8, [[23, 39, 51, 53, 54, 71, 83, 85, 86, 99, 101, 102, 113, 114, 116, 387, 389, 390, 401, 402, 404, 417, 418, 420, 432, 449, 450, 452, 464, 480], [7, 49, 82, 100, 385], [19, 37, 70, 112, 386], [21, 35, 388], [22, 67, 400], [38, 69, 416], [50, 81, 448], [52, 97], [84, 98]]), dataFor123⟩

private def mk399 : SeptSexticBoard := ⟨true, none, (9, [[498, 500, 118, 390, 497], [496, 7], [114, 388, 504], [116, 386], [112, 387], [14], [113, 389], [115, 385], [117, 391], [119], [120, 394], [122, 392], [124, 396], [126], [398]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨false, none, (121, [[454, 7, 451, 453, 458, 460, 466, 468, 482, 484], [450, 14], [452, 22], [38, 448], [70, 449], [15, 86, 456], [23, 78, 464], [30, 71], [39, 480, 74], [46, 67], [54, 69], [102, 11], [13, 82], [19, 76], [21, 98], [26, 100], [28], [35, 84], [37], [42], [44], [50], [52]]), fun _ => (0,[])⟩

def septSextic3_0Data : ℕ → SeptSexticBoard
  | 504 => mk504
  | 441 => mk441
  | 411 => mk411
  | 123 => mk123
  | 399 => mk399
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt504 : septSexticCheckedAt 3 0 504 (septSextic3_0Data 504) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt441 : septSexticCheckedAt 3 0 441 (septSextic3_0Data 441) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt411 : septSexticCheckedAt 3 0 411 (septSextic3_0Data 411) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt123 : septSexticCheckedAt 3 0 123 (septSextic3_0Data 123) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 3 0 399 (septSextic3_0Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 3 0 63 (septSextic3_0Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic3_0 : SeptSexticChecked 3 0 septSextic3_0Data := by
  have eq : firstSexticAnchors 3 0 = [504, 441, 411, 123, 399, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact certAt504
  · exact certAt441
  · exact certAt411
  · exact certAt123
  · exact certAt399
  · exact certAt63

end UnionClosedBoundary.NineMask
