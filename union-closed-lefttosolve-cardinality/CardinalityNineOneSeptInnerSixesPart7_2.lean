import CardinalityNineOneSeptInnerSixesBoard

namespace UnionClosedBoundary.NineMask

private def data2_0 : SeptSexticBoard := ⟨false, none, (7, [[440, 472, 488, 496, 120, 409, 410, 412, 425, 426, 428, 433, 434, 436, 449], [408, 480, 121, 122], [424, 464, 124, 460, 484], [432, 456, 465, 466, 468, 481, 482, 113], [56, 448], [88, 416, 457, 458], [104, 400], [112, 392], [57, 90, 393, 402], [58, 89, 394, 401], [60, 396, 417], [92, 404, 450], [105, 114, 418, 452], [106, 420, 25], [108, 385], [116, 386], [26, 97, 388], [28], [41, 82], [42, 81], [44], [49, 74], [50, 73], [52], [76], [84], [98], [100]]), fun _ => (0,[])⟩

private def data3_0 : SeptSexticBoard := ⟨false, none, (11, [[436, 468, 484, 496, 116, 405, 406, 412, 421, 422, 428, 433, 434, 440, 449], [404, 480, 117, 118], [420, 464, 124, 460, 488], [432, 452, 465, 466, 472, 481, 482, 113], [52, 448], [84, 416, 453, 454], [100, 400], [112, 388], [53, 86, 389, 402], [54, 85, 390, 401], [60, 396, 417], [92, 408, 450], [101, 114, 418, 456], [102, 424, 21], [108, 385], [120, 386], [22, 97, 392], [28], [37, 82], [38, 81], [44], [49, 70], [50, 69], [56], [76], [88], [98], [104]]), fun _ => (0,[])⟩

private def data4_0 : SeptSexticBoard := ⟨false, none, (15, [[496, 433, 434, 436, 440, 465, 466, 468, 472, 481, 482, 484, 488, 113, 387], [432, 114, 449, 390, 403, 410, 419, 426, 458], [464, 116, 417, 396, 405, 406, 422, 453, 454], [480, 120, 401, 394, 412, 425, 428, 457, 460], [112, 402, 420, 456, 409, 451], [400, 97, 421], [416, 81], [448, 49], [404, 418, 56, 393], [408, 450, 50, 389], [424, 452, 52], [82, 385], [84, 386], [88, 388], [98, 392], [100], [104], [19, 44], [21, 42], [22, 41], [25, 38], [26, 37], [28, 35], [51, 60], [53, 58], [54, 57], [67, 92], [69, 90], [70, 89], [73, 86], [74, 85], [76, 83], [99, 108], [101, 106], [102, 105], [115], [117], [118], [121], [122], [124]]), fun _ => (0,[])⟩

private def data5_0 : SeptSexticBoard := ⟨false, none, (15, [[496, 433, 434, 436, 440, 465, 466, 468, 472, 481, 482, 484, 488, 113, 387], [432, 114, 449, 390, 403, 410, 419, 426, 458], [464, 116, 417, 396, 405, 406, 422, 453, 454], [480, 120, 401, 394, 412, 425, 428, 457, 460], [112, 402, 420, 456, 409, 451], [400, 97, 421], [416, 81], [448, 49], [404, 418, 56, 393], [408, 450, 50, 389], [424, 452, 52], [82, 385], [84, 386], [88, 388], [98, 392], [100], [104], [19, 44], [21, 42], [22, 41], [25, 38], [26, 37], [28, 35], [51, 60], [53, 58], [54, 57], [67, 92], [69, 90], [70, 89], [73, 86], [74, 85], [76, 83], [99], [101], [102], [105], [106], [108], [115], [117], [118], [121], [122], [124]]), fun _ => (0,[])⟩

private def data6_0 : SeptSexticBoard := ⟨false, none, (7, [[440, 472, 488, 496, 120, 409, 410, 412, 425, 426, 428, 433, 434, 436, 449], [408, 480, 121, 457, 465], [424, 464, 122, 458, 482], [432, 456, 124, 468, 484], [56, 448], [88, 416, 460, 466], [104, 400, 481], [112, 392], [57, 393, 402, 420], [58, 394, 401], [60, 396, 417], [89, 404, 450], [90, 418, 452], [92, 385], [105, 386], [106, 388], [108], [113], [114], [116], [25], [26], [28], [41], [42], [44], [49], [50], [52], [73], [74], [76], [81], [82], [84], [97], [98], [100]]), fun _ => (0,[])⟩

private def data7_0 : SeptSexticBoard := ⟨false, none, (7, [[440, 472, 488, 496, 120, 409, 410, 412, 425, 426, 428, 433, 434, 436, 449], [408, 480, 121, 457, 465], [424, 464, 122, 458, 482], [432, 456, 124, 468, 484], [56, 448], [88, 416, 460, 466], [104, 400, 481], [112, 392], [57, 393, 402, 420], [58, 394, 401], [60, 396, 417], [89, 404, 450], [90, 418, 452], [92, 385], [105, 386], [106, 388], [108], [113], [114], [116], [25], [26], [28], [41], [42], [44], [49], [50], [52], [73], [74], [76], [81], [82], [84], [97], [98], [100]]), fun _ => (0,[])⟩

def innerSept7_2Data : ℕ → ℕ → SeptSexticBoard
  | 2, 0 => data2_0
  | 3, 0 => data3_0
  | 4, 0 => data4_0
  | 5, 0 => data5_0
  | 6, 0 => data6_0
  | 7, 0 => data7_0
  | _, _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at2_0 : innerSeptCheckedAt 7 2 2 0 (innerSept7_2Data 2 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at3_0 : innerSeptCheckedAt 7 2 3 0 (innerSept7_2Data 3 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at4_0 : innerSeptCheckedAt 7 2 4 0 (innerSept7_2Data 4 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at5_0 : innerSeptCheckedAt 7 2 5 0 (innerSept7_2Data 5 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at6_0 : innerSeptCheckedAt 7 2 6 0 (innerSept7_2Data 6 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at7_0 : innerSeptCheckedAt 7 2 7 0 (innerSept7_2Data 7 0) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

theorem innerSeptCheck7_2 : innerSeptChecked 7 2 innerSept7_2Data := by
  intro x hx y hy lo
  have xx := List.mem_range.mp hx
  have yy := List.mem_range.mp hy
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show y=0 by omega) with rfl
  · omega
  · omega
  · exact at2_0
  · exact at3_0
  · exact at4_0
  · exact at5_0
  · exact at6_0
  · exact at7_0

end UnionClosedBoundary.NineMask
