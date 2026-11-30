import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk399 : SeptSexticBoard := ⟨false, none, (31, [[480, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248], [224, 355, 357, 358, 361, 362, 364, 369, 370, 372, 376], [352, 433, 434, 436, 440, 465, 466, 468, 472, 387], [481, 482, 484, 488, 496, 99, 108, 177, 210, 306, 337, 389], [225, 354, 432, 116, 216, 390], [226, 353, 464, 120, 180, 393], [228, 360, 385, 113, 178, 308, 338], [232, 356, 386, 114, 209, 305, 344], [240, 388, 101, 106, 312], [368, 392, 102, 105, 212], [97, 184, 340, 394], [98, 396], [100, 131], [104, 133], [112, 134], [176, 259], [208, 261], [304, 137], [336, 138], [49, 140], [50, 265], [52, 266], [56, 262], [81, 268], [82], [84], [88]]), fun _ => (0,[])⟩

private def mk159 : SeptSexticBoard := ⟨false, none, (47, [[464, 241, 242, 244, 248, 369, 370, 372, 376, 433, 434, 436, 440, 481, 482, 484, 488], [336, 451, 453, 454, 457, 458, 460, 225, 418], [448, 339, 341, 342, 345, 346, 348, 113, 306], [465, 466, 468, 472, 496, 114, 147, 228, 305, 323, 424], [240, 337, 450, 149, 308, 332, 417], [338, 432, 449, 116, 150, 226], [340, 456, 145, 120, 353, 420], [344, 452, 146, 232, 354], [368, 148, 325, 330], [480, 152, 326, 329], [112, 153], [224, 154, 312], [304, 156], [321, 22], [322, 21], [324, 19], [328, 131], [352, 25], [416, 26], [356, 28], [360, 133], [97, 134], [98, 137], [100, 138], [104], [140, 289], [290], [292], [296]]), fun _ => (0,[])⟩

private def mk63 : SeptSexticBoard := ⟨false, none, (207, [[368, 433, 434, 436, 440, 51, 193, 242, 244, 248, 466, 482], [432, 369, 370, 372, 376, 53, 67, 92, 118, 228, 241, 341, 357, 468], [49, 496, 338, 356, 404, 418, 200, 465, 481], [50, 337, 360, 408, 417, 121, 196], [52, 344, 353, 401, 424, 194, 484], [56, 340, 354, 402, 420, 209, 329, 472, 488], [112, 385, 14, 339, 342, 345, 346, 348, 362, 410], [336, 54, 99, 108, 117, 358, 389], [352, 57, 83, 122, 212, 394], [400, 58, 113, 70, 124, 232, 361, 364], [416, 60, 114, 69, 216, 330, 406], [116, 464, 19, 105, 226, 325, 355, 421], [120, 480, 21, 102, 115, 210, 323], [240, 22, 321, 106, 396, 419, 422, 426], [25, 98, 388, 403, 425], [26, 97, 326, 387, 405, 428, 456], [28, 224, 390, 393], [35, 84, 392], [37, 82, 332, 409, 412, 449], [38, 81, 450], [41, 208], [42, 324, 89, 225], [44, 322, 85], [88, 386, 23, 101], [100, 11], [104, 7, 452], [328, 27, 86], [448, 13, 90], [29, 74], [30, 73], [39, 76], [43], [45], [46], [55], [59], [61], [62]]), fun _ => (0,[])⟩

def septSextic7_2Data : ℕ → SeptSexticBoard
  | 399 => mk399
  | 159 => mk159
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 7 2 399 (septSextic7_2Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt159 : septSexticCheckedAt 7 2 159 (septSextic7_2Data 159) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 7 2 63 (septSextic7_2Data 63) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic7_2 : SeptSexticChecked 7 2 septSextic7_2Data := by
  have eq : firstSexticAnchors 7 2 = [399, 159, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact certAt399
  · exact certAt159
  · exact certAt63

end UnionClosedBoundary.NineMask
