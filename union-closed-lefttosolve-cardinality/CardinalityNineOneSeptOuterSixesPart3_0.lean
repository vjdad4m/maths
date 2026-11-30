import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer504Pair : ℕ → Option SeptFiveWitness
  | 411 => some (9, [[486, 118, 496, 387, 485], [102, 400, 483], [480, 19], [112, 403], [99, 392], [101, 488], [103], [104], [110], [115], [117], [119], [120], [126], [408]])
  | 399 => some (7, [[496], [120], [112], [392]])
  | 63 => some (79, [[496, 51], [464, 53], [480, 54], [56], [112], [448], [472, 19], [488, 35], [120], [456, 21], [22], [37], [38], [88], [104]])
  | _ => none

private def outer504Mixed : ℕ → Option SeptFiveWitness
  | 7 => some (24, [[103, 391, 419, 421, 422, 451, 453, 454, 480, 11, 53, 86, 397, 398, 403, 405, 406], [39, 387, 75, 85, 456], [71, 389, 43, 54, 395, 424], [99, 390, 13, 55, 87, 432], [101, 416, 14, 51], [102, 448, 15, 83], [7, 104], [35, 77, 110, 392], [37, 78, 107, 488], [38, 79, 109], [67, 45, 400], [69, 46], [70, 47], [19, 117, 118, 464], [21, 115, 496], [22], [23, 112]])
  | 6 => some (25, [[422, 454, 102, 480, 391, 398, 406, 419, 421, 451, 453], [390, 103, 110, 118], [38, 448], [70, 416], [488, 39, 78, 387], [496, 54, 71, 389], [46, 86, 99, 432], [101, 424, 14], [456, 7], [464, 22], [35, 392], [37, 400], [67], [69], [104], [112]])
  | 4 => some (25, [[422, 454, 102, 480, 391, 398, 406, 419, 421, 451, 453], [390, 103, 110, 118], [38, 448], [70, 416], [488, 39, 78, 387], [496, 54, 71, 389], [46, 86, 99, 432], [101, 424, 14], [456, 7], [464, 22], [35, 392], [37, 400], [67], [69], [104], [112]])
  | _ => none
private def data504 : SeptOuterBoard := ⟨outer504Pair,outer504Mixed⟩

private def outer441Pair : ℕ → Option SeptFiveWitness
  | 474 => some (9, [[486, 500, 118, 466, 417], [484, 82, 433, 483], [102, 400, 485, 492], [116, 450], [100, 408], [49], [74], [90], [99, 392], [101, 458], [103], [108], [110], [115], [117], [119], [124], [126]])
  | 462 => some (8, [[119, 498, 500, 433, 454], [115, 432], [117, 450], [118, 452], [114], [116], [49], [70]])
  | 126 => some (88, [[417, 455, 486, 103], [385, 102], [416, 71], [483, 485, 425, 454], [433, 451, 484], [453, 482, 41], [99, 393], [101, 401], [424, 67], [432, 69], [450, 49], [452], [70], [98], [100], [392], [400]])
  | 459 => some (3, [[500, 124, 440], [116, 392, 498], [432, 74], [56, 450], [49], [57], [114, 385], [117, 433], [118], [122, 458], [125], [126], [393]])
  | 123 => some (73, [[432, 470, 486, 118], [400, 102], [416, 86], [498, 500, 433, 454], [440, 466, 484], [468, 482, 49], [114, 401], [116, 408], [417, 70], [424, 82], [450, 56], [452], [84], [98], [100], [385], [392]])
  | 455 => some (1, [[126], [122, 440, 450], [124, 452], [454], [56], [70]])
  | 95 => some (46, [[433, 83, 482, 485, 500], [85, 417, 498], [432, 67], [25], [49, 483, 484], [69, 424], [82, 440], [84], [416, 71], [41], [56], [57], [70, 425], [74], [75], [76], [77], [86], [87], [90], [91], [92], [93], [98], [99], [100], [101], [114], [115], [116], [117]])
  | _ => none
private def outer441Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data441 : SeptOuterBoard := ⟨outer441Pair,outer441Mixed⟩

private def outer411Pair : ℕ → Option SeptFiveWitness
  | 504 => some (9, [[486, 118, 496, 387, 485], [102, 400, 483], [480, 19], [112, 403], [99, 392], [101, 488], [103], [104], [110], [115], [117], [119], [120], [126], [408]])
  | 492 => some (8, [[119, 497, 498, 403, 484], [115, 401], [117, 402], [118, 480], [113], [114], [19], [100]])
  | 489 => some (3, [[500, 124, 488], [116, 392, 498], [480, 26], [104, 402], [97], [105], [114, 385], [117, 481], [118], [122, 410], [125], [126], [393]])
  | 485 => some (1, [[126], [504, 122, 410], [124, 484, 408], [120], [480, 26], [100]])
  | 125 => some (40, [[403, 97, 486, 498, 500], [387, 100, 497], [401, 98, 485], [402, 99, 484], [19, 480], [385, 102], [386, 101], [400, 103, 483], [11, 481], [25, 496], [26, 482], [27], [112, 393], [113, 392], [114, 394], [115], [116, 408], [117], [118], [119], [395], [409], [410]])
  | 483 => some (1, [[126], [504, 122, 410, 482], [124, 408], [120, 386], [480, 26], [98]])
  | 123 => some (35, [[408, 492, 500, 124], [392, 116], [400, 108], [504, 409], [410, 488], [484, 120, 393], [496, 394], [401, 100], [402, 104], [480, 25], [26], [112], [385], [386]])
  | 111 => some (24, [[103, 400], [99, 401, 498, 500], [101, 402, 497], [102, 403, 496], [97], [98], [100], [11], [19], [104], [105], [106], [107], [108], [109], [110], [112], [113], [114], [115], [116], [117], [118], [119]])
  | _ => none
private def outer411Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data411 : SeptOuterBoard := ⟨outer411Pair,outer411Mixed⟩

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 504 => some (7, [[496], [120], [112], [392]])
  | 497 => some (1, [[126], [122, 496, 394], [124, 396], [398], [14], [112]])
  | 123 => some (3, [[500, 504, 124, 396], [496, 117, 389], [116, 392, 497, 498], [120, 388], [112, 390], [13], [14], [113, 386], [114, 385], [118], [121, 393], [122, 394], [125], [126], [397], [398]])
  | 119 => some (3, [[504, 124, 396], [116, 392], [120, 393], [112, 394], [13], [14], [113], [114], [117], [118], [121], [122], [125], [126], [397], [398]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

def septOuter3_0Data : ℕ → SeptOuterBoard
  | 504 => data504
  | 441 => data441
  | 411 => data411
  | 399 => data399
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair504_0 : ∀ b ∈ [411, 123, 399, 63], checkSeptPair 3 0 504 b (septOuter3_0Data 504) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix504 : ∀ y ∈ eligibleInnerMarkings 3 0 504, checkSeptMixed 3 0 504 y (septOuter3_0Data 504) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert504 : septOuterCheckedAt 3 0 504 (septOuter3_0Data 504) := by
  refine ⟨?_,mix504⟩
  have eq : secondSexticAnchors 3 0 504 = [411, 123, 399, 63] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair504_0 b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair441_0 : ∀ b ∈ [474, 462, 126, 459, 123, 455], checkSeptPair 3 0 441 b (septOuter3_0Data 441) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair441_1 : ∀ b ∈ [95], checkSeptPair 3 0 441 b (septOuter3_0Data 441) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix441 : ∀ y ∈ eligibleInnerMarkings 3 0 441, checkSeptMixed 3 0 441 y (septOuter3_0Data 441) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert441 : septOuterCheckedAt 3 0 441 (septOuter3_0Data 441) := by
  refine ⟨?_,mix441⟩
  have eq : secondSexticAnchors 3 0 441 = ([474, 462, 126, 459, 123, 455] ++ [95]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair441_0 b h
  · exact pair441_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair411_0 : ∀ b ∈ [504, 492, 489, 485, 125, 483], checkSeptPair 3 0 411 b (septOuter3_0Data 411) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair411_1 : ∀ b ∈ [123, 111], checkSeptPair 3 0 411 b (septOuter3_0Data 411) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix411 : ∀ y ∈ eligibleInnerMarkings 3 0 411, checkSeptMixed 3 0 411 y (septOuter3_0Data 411) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert411 : septOuterCheckedAt 3 0 411 (septOuter3_0Data 411) := by
  refine ⟨?_,mix411⟩
  have eq : secondSexticAnchors 3 0 411 = ([504, 492, 489, 485, 125, 483] ++ [123, 111]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair411_0 b h
  · exact pair411_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [504, 497, 123, 119], checkSeptPair 3 0 399 b (septOuter3_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 3 0 399, checkSeptMixed 3 0 399 y (septOuter3_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 3 0 399 (septOuter3_0Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 3 0 399 = [504, 497, 123, 119] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair399_0 b hb

theorem septOuterCheck3_0 : septOuterChecked 3 0 septOuter3_0Data := by
  have eq : firstOuterSixes 3 0 = [504, 441, 411, 399] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact cert504
  · exact cert441
  · exact cert411
  · exact cert399

end UnionClosedBoundary.NineMask
