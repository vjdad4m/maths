import CardinalityNineOneSeptOneSixBoard

namespace UnionClosedBoundary.NineMask

private def mk399 : SeptSexticBoard := ⟨false, none, (143, [[368, 115, 117, 118, 241, 242, 244, 248, 259], [112, 261], [369, 370, 372, 376, 496, 121, 122, 124, 265], [113, 262], [114, 266], [116, 268], [120, 385], [240, 386], [388], [392]]), fun _ => (0,[])⟩

private def dataFor159 : ℕ → SeptFiveWitness
  | 481 => (1, [[158, 480], [30, 224], [352]])
  | 355 => (1, [[124, 158, 354], [30, 98], [156, 352], [28]])
  | 227 => (1, [[124, 158, 226], [30, 98], [156, 224], [28]])
  | 103 => (1, [[122, 124, 158, 248, 376, 102], [30, 120], [154, 98], [156, 100], [26], [28], [152]])
  | 143 => (3, [[124, 244, 248, 372, 376, 496, 156, 113, 118, 122, 242, 370], [116, 140, 121, 241, 369], [120, 148, 117], [240, 28], [368, 152], [112, 13], [14, 114], [21], [22], [25], [26], [29], [30], [133], [134], [137], [138], [141], [142], [145], [146], [149], [150], [153], [154], [157], [158]])
  | _ => (0,[])
private def mk159 : SeptSexticBoard := ⟨false, some [31], (1, [[30, 102, 106, 108, 114, 116, 120, 142, 150, 154, 156, 226, 228, 232, 240, 354, 356, 360, 368, 480], [14, 98, 146], [22, 100, 138], [26, 104, 134], [28, 112], [140, 224], [148, 352], [152]]), dataFor159⟩

private def dataFor63 : ℕ → SeptFiveWitness
  | 451 => (1, [[62, 124, 450], [60, 194], [322], [448]])
  | 199 => (1, [[62, 122, 124, 248, 376, 198], [58, 70], [60, 194], [120, 196], [56]])
  | 79 => (3, [[124, 244, 248, 372, 376, 496, 13, 113], [60, 240, 69, 118, 369, 370], [116, 14, 122, 242], [120, 53, 70, 241], [368, 76, 54, 117], [52, 73], [56, 77], [112, 61], [49, 74], [50, 78], [57, 114], [58, 121], [62]])
  | 31 => (33, [[30, 98, 124, 236, 244, 248, 364, 372, 376, 484, 488, 496], [14, 112, 230, 234, 358, 362, 482], [22, 104, 242, 370], [26, 100], [28, 102, 122, 232, 368], [7, 106, 116, 480], [11, 108, 114], [13, 110, 120, 226, 356], [15, 224], [19, 118, 228, 354], [21, 240, 360], [23, 352], [25], [27], [29], [38], [42], [44], [46], [50], [52], [54], [56], [58], [60], [62]])
  | _ => (0,[])
private def mk63 : SeptSexticBoard := ⟨false, some [], (3, [[60, 92, 108, 116, 120, 204, 212, 216, 228, 232, 240, 332, 340, 344, 356, 360, 368, 452, 456, 464, 480, 13, 22, 42, 49, 89, 90, 193, 198, 202, 210, 226, 322, 325, 329, 337, 353], [28, 100, 200, 336, 41, 46, 50, 78, 106, 197, 225, 326, 330, 354, 449, 450], [44, 84, 224, 328, 25, 30, 58, 114, 201, 209, 338], [52, 76, 208, 352, 26, 29, 57, 85, 105, 113], [56, 196, 14, 21, 45, 73, 98, 101], [88, 324, 37, 54, 86, 102, 194], [104, 448, 38, 53, 69, 82], [112, 70, 77, 321], [74, 81], [97]]), dataFor63⟩

def septSextic0_2Data : ℕ → SeptSexticBoard
  | 399 => mk399
  | 159 => mk159
  | 63 => mk63
  | _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt399 : septSexticCheckedAt 0 2 399 (septSextic0_2Data 399) := ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt159 : septSexticCheckedAt 0 2 159 (septSextic0_2Data 159) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem certAt63 : septSexticCheckedAt 0 2 63 (septSextic0_2Data 63) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedSeptSextic0_2 : SeptSexticChecked 0 2 septSextic0_2Data := by
  have eq : firstSexticAnchors 0 2 = [399, 159, 63] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact certAt399
  · exact certAt159
  · exact certAt63

end UnionClosedBoundary.NineMask
