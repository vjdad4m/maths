import CardinalityNineOneSeptInnerSixesBoard

namespace UnionClosedBoundary.NineMask

private def data0_2 : SeptSexticBoard := ⟨false, none, (62, [[67, 391, 454], [69, 390], [73, 327], [81, 263], [97, 326], [71, 89], [75, 85, 262], [77, 83], [99, 13], [101, 11], [105, 7], [113, 70], [19, 76], [21, 74], [25], [35, 84], [37, 82], [41], [49], [88], [98], [100], [104], [112]]), fun _ => (0,[])⟩

private def data0_3 : SeptSexticBoard := ⟨false, none, (55, [[73, 334, 398], [74], [76], [88, 270], [104], [75, 92], [77, 90], [78, 89], [105, 14], [106, 13], [108, 11], [120, 70], [25], [26, 69], [28, 67], [41], [42, 84], [44, 82], [56], [81], [97], [98], [100], [112]]), fun _ => (0,[])⟩

private def data0_4 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102, 120], [105], [106, 116], [108, 114], [113], [35], [37], [38, 88], [41], [42, 84], [44, 82], [49], [50, 76], [52, 74], [56, 70], [67], [69], [73], [81]]), fun _ => (0,[])⟩

private def data0_5 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102, 120], [105], [106, 116], [108, 114], [113], [35], [37], [38, 88], [41], [42, 84], [44, 82], [49], [50, 76], [52, 74], [56, 70], [67], [69], [73], [81]]), fun _ => (0,[])⟩

private def data0_6 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102, 120], [105], [106, 116], [108, 114], [113], [35], [37], [38, 88], [41], [42, 84], [44, 82], [49], [50, 76], [52, 74], [56, 70], [67], [69], [73], [81]]), fun _ => (0,[])⟩

private def data1_1 : SeptSexticBoard := ⟨false, none, (126, [[387, 13, 50, 279, 283, 295, 299, 327, 331, 339, 355, 398, 406, 410, 422, 426, 454, 458, 466, 482], [259, 28, 434], [386, 21, 43, 271, 307], [391, 395, 403, 419, 451, 25, 38], [263, 394, 41, 82], [267, 390, 37, 83], [275, 418, 69], [291, 402, 73, 23], [323, 49, 14], [450, 7, 56], [11, 52], [19, 44], [35, 29], [67, 45], [81, 15], [97, 22], [26, 39, 77], [27, 53, 70], [42, 71, 89], [51, 74, 85], [57, 75], [76, 99], [84], [88], [98], [100], [101], [104], [105], [112], [113]]), fun _ => (0,[])⟩

private def data1_2 : SeptSexticBoard := ⟨false, none, (59, [[454, 69, 391, 398, 406, 422], [390, 76, 327], [70], [84, 263], [100], [71, 92], [77, 86], [78, 85], [101, 14], [102, 13], [108, 7], [116, 67], [21, 74], [22, 73], [28], [37, 82], [38, 81], [44], [52], [88], [97], [98], [104], [112]]), fun _ => (0,[])⟩

private def data1_3 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99, 108], [101, 106], [102, 105], [113], [114], [116], [120], [35, 76], [37, 74], [38, 73], [41, 70], [42, 69], [44, 67], [49], [50], [52], [56], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data1_4 : SeptSexticBoard := ⟨false, none, (47, [[81], [82], [84], [88], [112], [83, 92], [85, 90], [86, 89], [113], [114], [116], [120], [19, 76], [21, 74], [22, 73], [25, 70], [26, 69], [28, 67], [49], [50], [52], [56], [97], [98], [100], [104]]), fun _ => (0,[])⟩

private def data1_5 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102], [105], [106], [108], [113], [114], [116], [120], [35], [37], [38], [41], [42], [44], [49], [50], [52], [56], [67], [69], [70], [73], [74], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data1_6 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102], [105], [106], [108], [113], [114], [116], [120], [35], [37], [38], [41], [42], [44], [49], [50], [52], [56], [67], [69], [70], [73], [74], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

def innerSept1_1Data : ℕ → ℕ → SeptSexticBoard
  | 0, 2 => data0_2
  | 0, 3 => data0_3
  | 0, 4 => data0_4
  | 0, 5 => data0_5
  | 0, 6 => data0_6
  | 1, 1 => data1_1
  | 1, 2 => data1_2
  | 1, 3 => data1_3
  | 1, 4 => data1_4
  | 1, 5 => data1_5
  | 1, 6 => data1_6
  | _, _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_2 : innerSeptCheckedAt 1 1 0 2 (innerSept1_1Data 0 2) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_3 : innerSeptCheckedAt 1 1 0 3 (innerSept1_1Data 0 3) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_4 : innerSeptCheckedAt 1 1 0 4 (innerSept1_1Data 0 4) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_5 : innerSeptCheckedAt 1 1 0 5 (innerSept1_1Data 0 5) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_6 : innerSeptCheckedAt 1 1 0 6 (innerSept1_1Data 0 6) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_1 : innerSeptCheckedAt 1 1 1 1 (innerSept1_1Data 1 1) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_2 : innerSeptCheckedAt 1 1 1 2 (innerSept1_1Data 1 2) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_3 : innerSeptCheckedAt 1 1 1 3 (innerSept1_1Data 1 3) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_4 : innerSeptCheckedAt 1 1 1 4 (innerSept1_1Data 1 4) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_5 : innerSeptCheckedAt 1 1 1 5 (innerSept1_1Data 1 5) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at1_6 : innerSeptCheckedAt 1 1 1 6 (innerSept1_1Data 1 6) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

theorem innerSeptCheck1_1 : innerSeptChecked 1 1 innerSept1_1Data := by
  intro x hx y hy lo
  have xx := List.mem_range.mp hx
  have yy := List.mem_range.mp hy
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;>
    rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · exact at0_2
  · exact at0_3
  · exact at0_4
  · exact at0_5
  · exact at0_6
  · omega
  · exact at1_1
  · exact at1_2
  · exact at1_3
  · exact at1_4
  · exact at1_5
  · exact at1_6

end UnionClosedBoundary.NineMask
