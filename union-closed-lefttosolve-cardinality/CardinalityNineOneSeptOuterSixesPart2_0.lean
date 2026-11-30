import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer444Pair : ℕ → Option SeptFiveWitness
  | 461 => some (4, [[123, 497, 498, 440, 457], [115, 432], [121, 449], [122, 392], [113], [114], [56], [73]])
  | 125 => some (124, [[451, 396], [449], [450], [67, 404], [388, 459, 467, 483], [392, 455, 83], [400, 71], [416, 75], [453, 458, 99, 432], [454, 457], [465, 482], [466, 481], [408, 69], [420, 73], [424, 70], [74], [81], [82], [97], [98]])
  | 455 => some (4, [[123, 440, 451], [121, 449], [122, 450], [56], [67]])
  | 95 => some (63, [[416, 71], [481, 70, 428, 490], [482, 69, 436, 497], [420, 67, 489, 498], [424, 81, 483, 485, 486], [432, 73], [74, 440], [82], [97], [98], [28], [44], [52], [56], [75], [77], [78], [83], [85], [86], [89], [90], [99], [101], [102], [105], [106], [113], [114]])
  | _ => none
private def outer444Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data444 : SeptOuterBoard := ⟨outer444Pair,outer444Mixed⟩

private def outer413Pair : ℕ → Option SeptFiveWitness
  | 492 => some (4, [[123, 497, 498, 409, 488], [115, 401], [121, 480], [122, 392], [113], [114], [25], [104]])
  | 486 => some (4, [[123, 504, 409, 482], [121, 408], [122, 480], [120], [25], [98]])
  | 126 => some (44, [[401, 483, 498, 115], [385, 114], [400, 99], [497, 405, 482], [409, 481], [496, 389], [113, 393], [404, 97], [408, 98], [480, 21], [25], [112], [388], [392]])
  | 485 => some (4, [[123, 504, 409, 481], [121, 408], [122, 480], [120, 385], [25], [97]])
  | 125 => some (44, [[401, 483, 498, 115], [385, 114], [400, 99], [497, 405, 482], [409, 481], [496, 389], [113, 393], [404, 97], [408, 98], [480, 21], [25], [112], [388], [392]])
  | 483 => some (3, [[124, 412, 480], [28], [29], [97], [98], [125], [126], [385], [481], [482]])
  | 111 => some (28, [[99, 497, 498], [97], [98, 401], [103, 496], [107, 400], [115], [101], [102], [105], [106], [113], [114], [100], [104], [112]])
  | _ => none
private def outer413Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data413 : SeptOuterBoard := ⟨outer413Pair,outer413Mixed⟩

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 500 => some (4, [[123, 395, 496], [121, 393], [122, 394], [11], [112]])
  | 497 => some (3, [[124, 496, 396], [112], [13], [14], [113], [125], [126], [385], [397], [398]])
  | 125 => some (5, [[498, 504, 122, 394, 497], [496, 11], [114, 392, 500], [120, 386], [112, 387], [14], [113, 388], [115, 385], [116, 390], [118], [121, 393], [123, 395], [124, 396], [126], [398]])
  | 119 => some (5, [[504, 122, 394], [114, 392], [120, 393], [112, 395], [11], [14], [113], [115], [116, 396], [118], [121], [123], [124], [126], [398]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

def septOuter2_0Data : ℕ → SeptOuterBoard
  | 444 => data444
  | 413 => data413
  | 399 => data399
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair444_0 : ∀ b ∈ [461, 125, 455, 95], checkSeptPair 2 0 444 b (septOuter2_0Data 444) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix444 : ∀ y ∈ eligibleInnerMarkings 2 0 444, checkSeptMixed 2 0 444 y (septOuter2_0Data 444) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert444 : septOuterCheckedAt 2 0 444 (septOuter2_0Data 444) := by
  refine ⟨?_,mix444⟩
  have eq : secondSexticAnchors 2 0 444 = [461, 125, 455, 95] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair444_0 b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair413_0 : ∀ b ∈ [492, 486, 126, 485, 125, 483], checkSeptPair 2 0 413 b (septOuter2_0Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair413_1 : ∀ b ∈ [111], checkSeptPair 2 0 413 b (septOuter2_0Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix413 : ∀ y ∈ eligibleInnerMarkings 2 0 413, checkSeptMixed 2 0 413 y (septOuter2_0Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert413 : septOuterCheckedAt 2 0 413 (septOuter2_0Data 413) := by
  refine ⟨?_,mix413⟩
  have eq : secondSexticAnchors 2 0 413 = ([492, 486, 126, 485, 125, 483] ++ [111]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair413_0 b h
  · exact pair413_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [500, 497, 125, 119], checkSeptPair 2 0 399 b (septOuter2_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 2 0 399, checkSeptMixed 2 0 399 y (septOuter2_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 2 0 399 (septOuter2_0Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 2 0 399 = [500, 497, 125, 119] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair399_0 b hb

theorem septOuterCheck2_0 : septOuterChecked 2 0 septOuter2_0Data := by
  have eq : firstOuterSixes 2 0 = [444, 413, 399] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact cert444
  · exact cert413
  · exact cert399

end UnionClosedBoundary.NineMask
