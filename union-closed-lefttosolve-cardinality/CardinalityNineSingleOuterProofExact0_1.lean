import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk0 : ∀ a ∈ [31, 47, 55, 79, 87, 103], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk1 : ∀ a ∈ [124, 143, 151, 167, 188, 199], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk2 : ∀ a ∈ [220, 236, 244, 248, 271, 279], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk3 : ∀ a ∈ [295, 316, 327, 348, 364, 372], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk4 : ∀ a ∈ [376, 391, 412, 428, 436, 440], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk5 : ∀ a ∈ [460, 468, 472, 484, 488, 496], fifthCheck 0 1 [] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0All : ∀ a ∈ oneOuterEligible (oneOuterHigh 0 1 []) false none 5, fifthCheck 0 1 [] a := by
  have eq : oneOuterEligible (oneOuterHigh 0 1 []) false none 5 = ([31, 47, 55, 79, 87, 103] ++ ([124, 143, 151, 167, 188, 199] ++ ([220, 236, 244, 248, 271, 279] ++ ([295, 316, 327, 348, 364, 372] ++ ([376, 391, 412, 428, 436, 440] ++ [460, 468, 472, 484, 488, 496]))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h
  · exact p0Chunk0 a h
  · exact p0Chunk1 a h
  · exact p0Chunk2 a h
  · exact p0Chunk3 a h
  · exact p0Chunk4 a h
  · exact p0Chunk5 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 0 1 [] (oneOuterResidualData 0 1 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, p0All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk0 : ∀ a ∈ [31, 47, 55, 79, 87, 103], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk1 : ∀ a ∈ [124, 143, 151, 167, 188, 199], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk2 : ∀ a ∈ [220, 236, 244, 248, 271, 279], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk3 : ∀ a ∈ [295, 316, 327, 348, 364, 372], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk4 : ∀ a ∈ [376, 391, 412, 428, 436, 440], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk5 : ∀ a ∈ [460, 468, 472, 484, 488, 496], fifthCheck 0 1 [252] a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1All : ∀ a ∈ oneOuterEligible (oneOuterHigh 0 1 [252]) false none 5, fifthCheck 0 1 [252] a := by
  have eq : oneOuterEligible (oneOuterHigh 0 1 [252]) false none 5 = ([31, 47, 55, 79, 87, 103] ++ ([124, 143, 151, 167, 188, 199] ++ ([220, 236, 244, 248, 271, 279] ++ ([295, 316, 327, 348, 364, 372] ++ ([376, 391, 412, 428, 436, 440] ++ [460, 468, 472, 484, 488, 496]))))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h|h|h
  · exact p1Chunk0 a h
  · exact p1Chunk1 a h
  · exact p1Chunk2 a h
  · exact p1Chunk3 a h
  · exact p1Chunk4 a h
  · exact p1Chunk5 a h

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 0 1 [252] (oneOuterResidualData 0 1 [252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, p1All⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact0_1 : checkedOneExact 0 1 := by
  have eq : (exceptionalInnerSixes 0).sublists = [[], [252]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact solved0
  · exact solved1

end UnionClosedBoundary.NineMask
