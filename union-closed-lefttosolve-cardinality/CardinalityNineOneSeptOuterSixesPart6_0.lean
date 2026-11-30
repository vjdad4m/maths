import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer455Pair : ℕ → Option SeptFiveWitness
  | 504 => some (9, [[438, 118, 454, 496], [54, 448, 414, 430, 435, 437], [390, 112], [432, 70], [7, 408], [30, 387, 440], [46, 389, 488], [51, 391, 424], [53, 453], [55], [56], [62], [67, 472], [69], [71], [88, 451], [94], [104], [110], [115], [117], [119], [120], [126]])
  | 473 => some (3, [[444, 492, 500, 124, 472], [428, 116, 434, 437, 449], [436, 108, 426, 429], [60, 448, 414, 430, 438, 442], [408, 45], [44, 409], [52, 454, 498], [88, 390, 490], [25], [30, 385], [42], [46], [50], [53], [54], [58], [61], [62], [70], [89], [94], [106], [109], [110], [114], [117], [118], [122], [125], [126]])
  | 441 => some (3, [[476, 492, 500, 124, 440], [92, 424, 453], [108, 408, 454, 490], [116, 385, 498], [432, 69], [452, 56, 474], [25, 450], [41], [49], [57], [70], [90, 409], [93], [94], [106, 425], [109], [110], [114, 433], [117], [118], [122], [125], [126]])
  | 411 => some (3, [[476, 492, 500, 504, 124], [488, 92, 409, 453], [496, 108, 454, 490], [116, 408, 497, 498], [120, 452, 410], [104], [112, 489], [25], [26], [69], [70], [93, 385], [94, 386], [105], [106], [109], [110], [113], [114], [117], [118], [121], [122], [125], [126]])
  | 123 => some (63, [[448], [449, 26, 428, 476, 504], [450, 25, 436, 497], [452, 41, 410, 473], [385, 90, 490, 498], [386, 89, 489], [388, 105], [451, 472, 42, 433], [453, 488, 28, 500], [454, 496, 44], [387, 88], [389, 104, 434], [390, 112, 409, 474], [408, 67], [424, 69], [432, 70, 492], [7, 412, 425], [49, 391, 426], [50], [52], [56], [71], [92, 440], [106], [108], [113], [114], [116], [120]])
  | 95 => some (63, [[448], [449, 26, 428, 476, 504], [450, 25, 436, 497], [452, 41, 410, 473], [385, 90, 490, 498], [386, 89, 489], [388, 105], [451, 472, 42, 433], [453, 488, 28, 500], [454, 496, 44], [387, 88], [389, 104, 434], [390, 112, 409, 474], [408, 67], [424, 69], [432, 70, 492], [7, 412, 425], [49, 391, 426], [50], [52], [56], [71], [92, 440], [106], [108], [113], [114], [116], [120]])
  | 63 => some (25, [[454, 490, 492, 110], [450, 500, 118], [452, 498, 54], [70, 488], [448, 46], [451, 496, 106], [453, 108], [71], [114, 449], [116], [7], [42], [44], [50], [52], [67], [69], [104], [112]])
  | _ => none
private def outer455Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data455 : SeptOuterBoard := ⟨outer455Pair,outer455Mixed⟩

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 497 => some (3, [[476, 492, 124, 496], [92, 480, 397], [108, 464, 398, 486, 490], [396, 112, 470, 474], [13, 465], [14], [81, 390], [86, 385], [90], [93], [94, 394], [97], [102, 481], [106], [109], [110], [113], [118], [122], [125], [126]])
  | 467 => some (3, [[476, 492, 500, 504, 124], [484, 92, 397, 465], [488, 116, 466, 486], [108, 464, 398, 490], [120, 396, 489], [100], [104, 485], [13], [14], [81], [82], [93, 385], [94, 386], [101], [102], [105], [106], [109], [110], [117], [118], [121], [122], [125], [126]])
  | 119 => some (63, [[464, 7, 483, 485, 486], [480, 11, 467, 473, 474], [385, 86, 476, 500], [386, 85, 497], [388, 83, 498], [392, 99], [465, 482, 396, 90, 470], [466, 481, 89, 395], [468, 488, 387, 101], [472, 484, 13, 469], [496, 389, 92, 492], [390, 81], [393, 82, 490, 504], [394, 84], [88, 397, 489], [97, 391], [98, 398], [100], [104], [112], [14], [102], [105], [106], [108], [113], [114], [116], [120]])
  | 95 => some (63, [[464, 7, 483, 485, 486], [480, 11, 467, 473, 474], [385, 86, 476, 500], [386, 85, 497], [388, 83, 498], [392, 99], [465, 482, 396, 90, 470], [466, 481, 89, 395], [468, 488, 387, 101], [472, 484, 13, 469], [496, 389, 92, 492], [390, 81], [393, 82, 490, 504], [394, 84], [88, 397, 489], [97, 391], [98, 398], [100], [104], [112], [14], [102], [105], [106], [108], [113], [114], [116], [120]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

def septOuter6_0Data : ℕ → SeptOuterBoard
  | 455 => data455
  | 399 => data399
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair455_0 : ∀ b ∈ [504, 473, 441, 411, 123, 95], checkSeptPair 6 0 455 b (septOuter6_0Data 455) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair455_1 : ∀ b ∈ [63], checkSeptPair 6 0 455 b (septOuter6_0Data 455) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix455 : ∀ y ∈ eligibleInnerMarkings 6 0 455, checkSeptMixed 6 0 455 y (septOuter6_0Data 455) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert455 : septOuterCheckedAt 6 0 455 (septOuter6_0Data 455) := by
  refine ⟨?_,mix455⟩
  have eq : secondSexticAnchors 6 0 455 = ([504, 473, 441, 411, 123, 95] ++ [63]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair455_0 b h
  · exact pair455_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [497, 467, 119, 95], checkSeptPair 6 0 399 b (septOuter6_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 6 0 399, checkSeptMixed 6 0 399 y (septOuter6_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 6 0 399 (septOuter6_0Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 6 0 399 = [497, 467, 119, 95] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair399_0 b hb

theorem septOuterCheck6_0 : septOuterChecked 6 0 septOuter6_0Data := by
  have eq : firstOuterSixes 6 0 = [455, 399] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact cert455
  · exact cert399

end UnionClosedBoundary.NineMask
