import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk455 : SeptSexticBoard := ⟨true, none, (383, [[385, 30], [386, 29], [388, 27], [448, 43], [387, 28, 488], [389, 26, 496], [390, 25], [408, 7], [424, 67], [432, 69], [449, 42, 412], [450, 41, 436], [452, 49, 410], [44, 323, 409, 434], [50, 325, 425, 472], [52, 391, 426], [56, 263], [70, 281, 428], [88, 433, 451], [104, 453], [112, 454], [259, 60], [261, 58], [262, 57], [280, 71], [296], [304], [321, 46, 440], [322, 45], [324, 51], [53, 282], [54, 297], [89, 298], [90, 300], [92, 305], [105, 284], [106, 308], [108, 306], [113, 326], [114], [116], [120], [312], [344], [360], [368]]), fun _ => (0,[])⟩

private def mk399 : SeptSexticBoard := ⟨true, none, (319, [[464, 99], [480, 83], [81, 482, 396], [82, 481], [84, 488, 387], [88, 484], [97, 466], [98, 465], [100, 472], [104, 468], [112, 389], [336], [352], [385, 86], [386, 85], [388, 89], [392, 101], [496, 90, 390], [92, 353, 394], [102, 337], [105, 338], [106, 340, 393], [108, 259], [113, 262], [114, 261], [116, 265], [120], [344, 7], [354, 13], [356, 11], [360], [368, 14], [266], [268]]), fun _ => (0,[])⟩

private def mk335 : SeptSexticBoard := ⟨true, none, (287, [[480, 7], [112, 419, 428, 485, 486], [416, 71], [481, 114, 268, 490, 504], [482, 113, 332, 421, 440, 489], [484, 120, 259, 497, 498], [488, 116, 323, 422, 433], [496, 67, 425], [368, 11, 483], [417, 70, 376, 492, 500], [418, 69, 472], [420, 73, 370], [424, 51, 325, 466], [432, 74], [464, 13, 426], [49, 326], [50, 329, 468], [52, 330, 465], [56], [76, 305], [304, 75], [321, 54], [322, 53], [324, 57, 434], [328, 115], [400, 77], [14, 372, 401], [58, 261], [60, 369, 402], [78, 306], [117, 262], [118, 266, 436], [121, 308], [122, 265], [124, 404], [312], [408]]), fun _ => (0,[])⟩

private def mk287 : SeptSexticBoard := ⟨true, none, (79, [[496, 275], [368], [464], [480, 277], [112], [273, 498, 500, 504], [274, 497, 484], [276, 481], [280, 482], [352], [448], [369, 466, 488, 284], [370, 465, 28], [372, 472, 19], [376, 468, 259], [113, 278, 456], [114, 281, 452], [116, 282, 449], [120, 450], [353, 22], [354, 21], [356, 25], [360], [26], [97], [98], [100], [104], [261], [262], [265], [266], [268]]), fun _ => (0,[])⟩

private def mk95 : SeptSexticBoard := ⟨false, none, (255, [[289, 390, 408, 74, 54, 302, 314, 316, 364, 370, 372], [290, 389, 456, 25, 101, 301, 361, 369, 425, 433, 481], [292, 387, 464, 26, 99, 307, 313, 362, 426, 434], [296, 401, 450, 7, 113, 310, 355, 357, 419, 421, 484], [304, 393, 452, 14, 105, 295, 428, 482], [352, 394, 404, 13, 51, 299, 309, 391, 403, 409, 422, 440], [385, 294, 312, 76, 43, 53, 114, 406, 410, 436], [386, 293, 360, 28, 102, 453, 460, 468, 496], [388, 291, 368, 73, 46, 358, 458, 488], [392, 305, 354, 22, 45, 120], [400, 297, 356, 67, 58, 376], [416, 11, 60, 397, 398, 405, 412, 472], [448, 298, 308, 19, 395], [300, 306, 353, 21, 454], [396, 402, 417, 38, 81, 451], [418, 449, 37, 82], [420, 35, 84, 457, 465, 466], [424, 49, 70], [432, 41, 23, 116], [480, 42, 69], [44, 27], [50, 15, 108], [52, 71, 106], [56, 39, 75], [88], [97, 29], [98, 30, 57], [100, 83], [104, 85], [112, 77], [78], [86], [89], [90], [92]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨false, none, (67, [[60, 348, 364, 372, 376, 460, 468, 472, 484, 488, 496], [28, 356, 456], [44, 340, 480], [52, 332, 464], [56, 452], [61, 124, 344], [62, 92, 360], [29, 108, 368], [30, 116, 328], [45, 120, 324], [46, 84], [53, 76], [54, 88], [57, 100], [58, 336], [13, 112], [14, 352], [21, 104], [22, 448], [25], [26], [37], [38], [41], [42], [49], [50]]), fun _ => (0,[])⟩

def septSextic6_1Data : ℕ → SeptSexticBoard
  | 455 => mk455
  | 399 => mk399
  | 335 => mk335
  | 287 => mk287
  | 95 => mk95
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt455 : septSexticCheckedAt 6 1 455 (septSextic6_1Data 455) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 6 1 399 (septSextic6_1Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt335 : septSexticCheckedAt 6 1 335 (septSextic6_1Data 335) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt287 : septSexticCheckedAt 6 1 287 (septSextic6_1Data 287) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt95 : septSexticCheckedAt 6 1 95 (septSextic6_1Data 95) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 6 1 63 (septSextic6_1Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic6_1 : SeptSexticChecked 6 1 septSextic6_1Data := by
  have eq : firstSexticAnchors 6 1 = [455, 399, 335, 287, 95, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact certAt455
  · exact certAt399
  · exact certAt335
  · exact certAt287
  · exact certAt95
  · exact certAt63

end UnionClosedBoundary.NineMask
