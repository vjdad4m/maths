import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk0 : ∀ a ∈ [31, 47, 55, 59, 79, 87], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk1 : ∀ a ∈ [91, 103, 107, 115, 124, 143], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk2 : ∀ a ∈ [151, 155, 167, 171, 179, 188], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk3 : ∀ a ∈ [199, 203, 211, 220, 227, 236], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk4 : ∀ a ∈ [244, 248, 271, 279, 283, 295], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk5 : ∀ a ∈ [299, 307, 316, 327, 331, 339], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk6 : ∀ a ∈ [348, 355, 364, 372, 376, 391], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk7 : ∀ a ∈ [395, 403, 412, 419, 428, 436], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk8 : ∀ a ∈ [440, 451, 460, 468, 472, 484], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk9 : ∀ a ∈ [488, 496], fifthCheck 0 0 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0All : ∀ a ∈ oneOuterEligible (oneOuterHigh 0 0 []) false none 5, fifthCheck 0 0 [] a := by
  have eq : oneOuterEligible (oneOuterHigh 0 0 []) false none 5 = ([31, 47, 55, 59, 79, 87] ++ ([91, 103, 107, 115, 124, 143] ++ ([151, 155, 167, 171, 179, 188] ++ ([199, 203, 211, 220, 227, 236] ++ ([244, 248, 271, 279, 283, 295] ++ ([299, 307, 316, 327, 331, 339] ++ ([348, 355, 364, 372, 376, 391] ++ ([395, 403, 412, 419, 428, 436] ++ ([440, 451, 460, 468, 472, 484] ++ [488, 496]))))))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h
  · exact p0Chunk0 a h
  · exact p0Chunk1 a h
  · exact p0Chunk2 a h
  · exact p0Chunk3 a h
  · exact p0Chunk4 a h
  · exact p0Chunk5 a h
  · exact p0Chunk6 a h
  · exact p0Chunk7 a h
  · exact p0Chunk8 a h
  · exact p0Chunk9 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 0 0 [] (oneOuterResidualData 0 0 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, p0All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk0 : ∀ a ∈ [31, 47, 55, 59, 79, 87], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk1 : ∀ a ∈ [91, 103, 107, 115, 124, 143], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk2 : ∀ a ∈ [151, 155, 167, 171, 179, 188], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk3 : ∀ a ∈ [199, 203, 211, 220, 227, 236], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk4 : ∀ a ∈ [244, 248, 271, 279, 283, 295], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk5 : ∀ a ∈ [299, 307, 316, 327, 331, 339], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk6 : ∀ a ∈ [348, 355, 364, 372, 376, 391], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk7 : ∀ a ∈ [395, 403, 412, 419, 428, 436], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk8 : ∀ a ∈ [440, 451, 460, 468, 472, 484], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk9 : ∀ a ∈ [488, 496], fifthCheck 0 0 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1All : ∀ a ∈ oneOuterEligible (oneOuterHigh 0 0 [252]) false none 5, fifthCheck 0 0 [252] a := by
  have eq : oneOuterEligible (oneOuterHigh 0 0 [252]) false none 5 = ([31, 47, 55, 59, 79, 87] ++ ([91, 103, 107, 115, 124, 143] ++ ([151, 155, 167, 171, 179, 188] ++ ([199, 203, 211, 220, 227, 236] ++ ([244, 248, 271, 279, 283, 295] ++ ([299, 307, 316, 327, 331, 339] ++ ([348, 355, 364, 372, 376, 391] ++ ([395, 403, 412, 419, 428, 436] ++ ([440, 451, 460, 468, 472, 484] ++ [488, 496]))))))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h
  · exact p1Chunk0 a h
  · exact p1Chunk1 a h
  · exact p1Chunk2 a h
  · exact p1Chunk3 a h
  · exact p1Chunk4 a h
  · exact p1Chunk5 a h
  · exact p1Chunk6 a h
  · exact p1Chunk7 a h
  · exact p1Chunk8 a h
  · exact p1Chunk9 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 0 0 [252] (oneOuterResidualData 0 0 [252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, p1All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact0_0 : checkedOneExact 0 0 := by
  have eq : (exceptionalInnerSixes 0).sublists = [[], [252]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact solved0
  · exact solved1

end UnionClosedBoundary.NineMask
