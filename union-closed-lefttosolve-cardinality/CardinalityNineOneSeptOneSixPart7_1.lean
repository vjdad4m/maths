import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk399 : SeptSexticBoard := ⟨true, none, (319, [[464, 99], [480, 83], [81, 482, 396], [82, 481], [84, 488, 387], [88, 484], [97, 466], [98, 465], [100, 472], [104, 468], [112, 389], [336], [352], [385, 86], [386, 85], [388, 89], [392, 101], [496, 90, 390], [92, 353, 394], [102, 337], [105, 338], [106, 340, 393], [108, 432], [113, 262], [114, 261], [116, 259], [120], [344, 7], [354, 13], [356, 11], [360], [368, 14], [49], [50], [52], [56], [265], [266], [268], [304]]), fun _ => (0,[])⟩

private def mk287 : SeptSexticBoard := ⟨true, none, (291, [[28, 449, 462, 470, 474], [476, 124, 261, 440, 492, 500], [460, 29, 368, 444], [468, 30, 360], [472, 108, 277, 454, 461], [116, 456, 285, 469], [120, 452, 286], [284, 97, 458, 473, 504], [464, 13, 380], [14, 372, 453, 466, 488], [21, 364, 450], [22, 376, 428], [25, 356], [26, 420, 457], [100, 281], [104, 278, 465], [112, 269], [268, 113], [276, 105], [280, 101], [448, 15], [7, 424], [11, 432], [19, 436], [23, 352], [27, 416], [31], [98], [102, 265, 496], [106, 273, 484], [109, 262], [110, 274], [114, 270], [117, 480], [118, 266], [121, 282], [122], [125], [126]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨false, none, (95, [[416, 7, 88, 355, 357, 358, 361, 362, 364, 369, 370, 372], [417, 422, 426, 428, 434, 436, 440, 482, 484, 488, 496], [418, 421, 425, 433, 481, 356, 396, 464, 56, 67, 405, 457], [420, 419, 353, 393, 402, 42, 326, 391, 451, 458], [424, 354, 387, 404, 37, 329, 398, 453, 454, 460], [432, 360, 389, 394, 35, 84, 409, 465, 466], [480, 390, 401, 41, 82, 325, 395, 412, 472], [352, 408, 11, 397, 403, 406], [385, 368, 38, 105, 330], [386, 44, 81, 376, 468], [388, 49, 74, 410], [392, 50, 69], [400, 97, 14], [448, 52, 99], [449, 98, 13, 340], [450, 100, 19, 344], [452, 104, 21, 323], [456, 112, 43], [321, 22, 106], [322, 25, 101], [324, 26, 113], [328, 39, 114], [336, 45, 102], [28, 337], [46, 73, 116, 338], [51, 70, 120], [53, 76], [54, 108], [57, 332], [58], [60]]), fun _ => (0,[])⟩

def septSextic7_1Data : ℕ → SeptSexticBoard
  | 399 => mk399
  | 287 => mk287
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 7 1 399 (septSextic7_1Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt287 : septSexticCheckedAt 7 1 287 (septSextic7_1Data 287) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 7 1 63 (septSextic7_1Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic7_1 : SeptSexticChecked 7 1 septSextic7_1Data := by
  have eq : firstSexticAnchors 7 1 = [399, 287, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact certAt399
  · exact certAt287
  · exact certAt63

end UnionClosedBoundary.NineMask
