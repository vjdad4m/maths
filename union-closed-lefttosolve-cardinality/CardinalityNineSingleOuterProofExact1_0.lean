import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk0 : ∀ a ∈ [31, 47, 55, 59, 79, 87], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk1 : ∀ a ∈ [91, 103, 107, 115, 124, 143], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk2 : ∀ a ∈ [151, 155, 167, 171, 179, 188], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk3 : ∀ a ∈ [199, 203, 211, 220, 227, 236], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk4 : ∀ a ∈ [244, 248, 271, 279, 295, 316], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk5 : ∀ a ∈ [327, 348, 364, 372, 391, 412], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk6 : ∀ a ∈ [428, 436, 460, 468, 484], fifthCheck 1 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0All : ∀ a ∈ oneOuterEligible (oneOuterHigh 1 0 []) false none 5, fifthCheck 1 0 [] a := by
  have eq : oneOuterEligible (oneOuterHigh 1 0 []) false none 5 = ([31, 47, 55, 59, 79, 87] ++ ([91, 103, 107, 115, 124, 143] ++ ([151, 155, 167, 171, 179, 188] ++ ([199, 203, 211, 220, 227, 236] ++ ([244, 248, 271, 279, 295, 316] ++ ([327, 348, 364, 372, 391, 412] ++ [428, 436, 460, 468, 484])))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h|h
  · exact p0Chunk0 a h
  · exact p0Chunk1 a h
  · exact p0Chunk2 a h
  · exact p0Chunk3 a h
  · exact p0Chunk4 a h
  · exact p0Chunk5 a h
  · exact p0Chunk6 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 1 0 [] (oneOuterResidualData 1 0 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, p0All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk0 : ∀ a ∈ [31, 47, 55, 59, 79, 87], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk1 : ∀ a ∈ [91, 103, 107, 115, 124, 143], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk2 : ∀ a ∈ [151, 155, 167, 171, 179, 188], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk3 : ∀ a ∈ [199, 203, 211, 220, 227, 236], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk4 : ∀ a ∈ [244, 248, 271, 279, 295, 316], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk5 : ∀ a ∈ [327, 348, 364, 372, 391, 412], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk6 : ∀ a ∈ [428, 436, 460, 468, 484], fifthCheck 1 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1All : ∀ a ∈ oneOuterEligible (oneOuterHigh 1 0 [252]) false none 5, fifthCheck 1 0 [252] a := by
  have eq : oneOuterEligible (oneOuterHigh 1 0 [252]) false none 5 = ([31, 47, 55, 59, 79, 87] ++ ([91, 103, 107, 115, 124, 143] ++ ([151, 155, 167, 171, 179, 188] ++ ([199, 203, 211, 220, 227, 236] ++ ([244, 248, 271, 279, 295, 316] ++ ([327, 348, 364, 372, 391, 412] ++ [428, 436, 460, 468, 484])))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h|h
  · exact p1Chunk0 a h
  · exact p1Chunk1 a h
  · exact p1Chunk2 a h
  · exact p1Chunk3 a h
  · exact p1Chunk4 a h
  · exact p1Chunk5 a h
  · exact p1Chunk6 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 1 0 [252] (oneOuterResidualData 1 0 [252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, p1All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact1_0 : checkedOneExact 1 0 := by
  have eq : (exceptionalInnerSixes 1).sublists = [[], [252]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact solved0
  · exact solved1

end UnionClosedBoundary.NineMask
