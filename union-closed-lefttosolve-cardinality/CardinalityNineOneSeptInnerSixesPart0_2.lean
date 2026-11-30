import CardinalityNineOneSeptInnerSixesBoard

namespace UnionClosedBoundary.NineMask

private def data0_2 : SeptSexticBoard := ⟨false, none, (31, [[97, 419, 451], [98, 387], [100, 227, 355], [104, 163, 323], [112, 195, 291], [99, 108], [101, 106, 131], [102, 105, 259], [113, 38], [114, 37], [116, 35], [120, 67], [41, 70], [42, 69], [44], [49, 74], [50, 73], [52], [56], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data0_3 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99, 108], [101, 106], [102, 105], [113, 38], [114, 37], [116, 35], [120], [41, 70], [42, 69], [44, 67], [49], [50], [52], [56], [73], [74], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data0_4 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99, 108], [101, 106], [102, 105], [113], [114], [116], [120], [35, 76], [37, 74], [38, 73], [41, 70], [42, 69], [44, 67], [49], [50], [52], [56], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data0_5 : SeptSexticBoard := ⟨false, none, (47, [[81], [82], [84], [88], [112], [83, 92], [85, 90], [86, 89], [113], [114], [116], [120], [19, 76], [21, 74], [22, 73], [25, 70], [26, 69], [28, 67], [49], [50], [52], [56], [97], [98], [100], [104]]), fun _ => (0,[])⟩

private def data0_6 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102], [105], [106], [108], [113], [114], [116], [120], [35], [37], [38], [41], [42], [44], [49], [50], [52], [56], [67], [69], [70], [73], [74], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

private def data0_7 : SeptSexticBoard := ⟨false, none, (31, [[97], [98], [100], [104], [112], [99], [101], [102], [105], [106], [108], [113], [114], [116], [120], [35], [37], [38], [41], [42], [44], [49], [50], [52], [56], [67], [69], [70], [73], [74], [76], [81], [82], [84], [88]]), fun _ => (0,[])⟩

def innerSept0_2Data : ℕ → ℕ → SeptSexticBoard
  | 0, 2 => data0_2
  | 0, 3 => data0_3
  | 0, 4 => data0_4
  | 0, 5 => data0_5
  | 0, 6 => data0_6
  | 0, 7 => data0_7
  | _, _ => ⟨false, none, (0,[]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_2 : innerSeptCheckedAt 0 2 0 2 (innerSept0_2Data 0 2) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_3 : innerSeptCheckedAt 0 2 0 3 (innerSept0_2Data 0 3) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_4 : innerSeptCheckedAt 0 2 0 4 (innerSept0_2Data 0 4) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_5 : innerSeptCheckedAt 0 2 0 5 (innerSept0_2Data 0 5) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_6 : innerSeptCheckedAt 0 2 0 6 (innerSept0_2Data 0 6) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem at0_7 : innerSeptCheckedAt 0 2 0 7 (innerSept0_2Data 0 7) := by
  exact ⟨by decide +kernel,Or.inl rfl,fun _ _ => Or.inl rfl⟩

theorem innerSeptCheck0_2 : innerSeptChecked 0 2 innerSept0_2Data := by
  intro x hx y hy lo
  have xx := List.mem_range.mp hx
  have yy := List.mem_range.mp hy
  rcases (show x=0 by omega) with rfl
  rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · exact at0_2
  · exact at0_3
  · exact at0_4
  · exact at0_5
  · exact at0_6
  · exact at0_7

end UnionClosedBoundary.NineMask
