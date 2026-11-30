import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 497 => some (1, [[126, 398, 496], [142, 240], [270, 368], [14], [112]])
  | 243 => some (1, [[126, 252, 380, 242, 398], [124, 142], [114, 270], [240, 396], [14], [112], [140], [268]])
  | 119 => some (9, [[118, 138, 252, 376], [114, 140, 380, 504], [116, 142, 250, 378], [112, 270], [7], [14, 248], [113, 266], [115, 392], [117, 268], [120, 394], [122, 396], [124, 398], [126]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

private def outer159Pair : ℕ → Option SeptFiveWitness
  | 483 => some (1, [[126, 252, 380, 158, 482], [124, 226], [30, 354], [156, 480], [28], [98], [224], [352]])
  | 359 => some (9, [[358, 26, 252, 380, 504], [102, 152, 378], [354, 28, 250], [356, 30, 248], [98, 156], [100, 154], [352, 126, 158], [7], [97], [99, 376], [101], [103], [120, 355], [122, 353], [124, 357]])
  | 231 => some (11, [[228, 380, 504], [100], [224], [252, 229, 376], [124, 230], [248, 101], [102, 156], [120, 133], [225, 28], [226], [97], [98], [134], [152]])
  | 111 => some (49, [[14], [110, 158], [15], [30], [102, 154], [106, 150], [108, 146], [156, 98], [7], [11], [13], [22], [26], [28], [100], [104], [148], [152]])
  | _ => none
private def outer159Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data159 : SeptOuterBoard := ⟨outer159Pair,outer159Mixed⟩

def septOuter0_2Data : ℕ → SeptOuterBoard
  | 399 => data399
  | 159 => data159
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [497, 243, 119], checkSeptPair 0 2 399 b (septOuter0_2Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 0 2 399, checkSeptMixed 0 2 399 y (septOuter0_2Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 0 2 399 (septOuter0_2Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 0 2 399 = [497, 243, 119] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair399_0 b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair159_0 : ∀ b ∈ [483, 359, 231, 111], checkSeptPair 0 2 159 b (septOuter0_2Data 159) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix159 : ∀ y ∈ eligibleInnerMarkings 0 2 159, checkSeptMixed 0 2 159 y (septOuter0_2Data 159) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert159 : septOuterCheckedAt 0 2 159 (septOuter0_2Data 159) := by
  refine ⟨?_,mix159⟩
  have eq : secondSexticAnchors 0 2 159 = [483, 359, 231, 111] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair159_0 b hb

theorem septOuterCheck0_2 : septOuterChecked 0 2 septOuter0_2Data := by
  have eq : firstOuterSixes 0 2 = [399, 159] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact cert399
  · exact cert159

end UnionClosedBoundary.NineMask
