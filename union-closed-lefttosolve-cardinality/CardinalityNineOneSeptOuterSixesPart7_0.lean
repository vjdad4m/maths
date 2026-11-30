import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 497 => some (3, [[444, 476, 492, 124, 496], [60, 464, 397], [92, 432, 398, 470, 474], [108, 385, 486, 490], [396, 112, 438, 442], [480, 13], [14], [49, 390], [54, 394, 433], [58], [61], [62], [81], [86, 465], [90], [93], [94], [97], [102, 481], [106], [109], [110], [113], [118], [122], [125], [126]])
  | 435 => some (3, [[444, 476, 492, 500, 504, 124], [468, 488, 60, 397, 433], [472, 484, 13, 469], [92, 432, 398, 470, 474], [108, 385, 486, 490], [116, 396, 434], [120, 386, 473, 489], [84, 485], [88], [100], [104], [14], [49], [50], [61], [62], [85], [86], [89], [90], [93], [94], [101], [102], [105], [106], [109], [110], [117], [118], [121], [122], [125], [126]])
  | 119 => some (51, [[396, 81, 470, 474, 482], [388, 89, 489, 504], [392, 85, 485, 500], [476, 492, 397, 52], [398, 468, 488, 60], [472, 484, 13, 444], [92, 389, 440, 466, 473], [108, 390, 481, 490], [393, 84], [394, 100, 465], [464, 14, 486], [480, 7, 469], [88, 387, 436], [104, 395], [385, 86], [386, 94], [11, 432], [15], [56], [82, 391], [90, 496], [93], [97], [98], [101], [102], [105], [106], [109], [110], [112], [116], [120], [124]])
  | 63 => some (51, [[396, 81, 470, 474, 482], [388, 89, 489, 504], [392, 85, 485, 500], [476, 492, 397, 52], [398, 468, 488, 60], [472, 484, 13, 444], [92, 389, 440, 466, 473], [108, 390, 481, 490], [393, 84], [394, 100, 465], [464, 14, 486], [480, 7, 469], [88, 387, 436], [104, 395], [385, 86], [386, 94], [11, 432], [15], [56], [82, 391], [90, 496], [93], [97], [98], [101], [102], [105], [106], [109], [110], [112], [116], [120], [124]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

def septOuter7_0Data : ℕ → SeptOuterBoard
  | 399 => data399
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [497, 435, 119, 63], checkSeptPair 7 0 399 b (septOuter7_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 7 0 399, checkSeptMixed 7 0 399 y (septOuter7_0Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 7 0 399 (septOuter7_0Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 7 0 399 = [497, 435, 119, 63] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair399_0 b hb

theorem septOuterCheck7_0 : septOuterChecked 7 0 septOuter7_0Data := by
  have eq : firstOuterSixes 7 0 = [399] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl
  · exact cert399

end UnionClosedBoundary.NineMask
