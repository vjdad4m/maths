import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p3Chunk0 : ∀ a ∈ [63, 95, 111, 119, 123, 159], profileCertificate (sixAnchorHigh 3 a) (oneOuterAllowed (sixAnchorHigh 3 a) true none) true (oneOuterStrongSixData 3 a).1 (oneOuterStrongSixData 3 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p3Chunk1 : ∀ a ∈ [175, 183, 187, 207, 215, 219], profileCertificate (sixAnchorHigh 3 a) (oneOuterAllowed (sixAnchorHigh 3 a) true none) true (oneOuterStrongSixData 3 a).1 (oneOuterStrongSixData 3 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p3Chunk2 : ∀ a ∈ [252, 380, 444, 476], profileCertificate (sixAnchorHigh 3 a) (oneOuterAllowed (sixAnchorHigh 3 a) true none) true (oneOuterStrongSixData 3 a).1 (oneOuterStrongSixData 3 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p3All : ∀ a ∈ oneUsefulSixes 3, profileCertificate (sixAnchorHigh 3 a) (oneOuterAllowed (sixAnchorHigh 3 a) true none) true (oneOuterStrongSixData 3 a).1 (oneOuterStrongSixData 3 a).2 := by
  have eq : oneUsefulSixes 3 = ([63, 95, 111, 119, 123, 159] ++ ([175, 183, 187, 207, 215, 219] ++ [252, 380, 444, 476])) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h
  · exact p3Chunk0 a h
  · exact p3Chunk1 a h
  · exact p3Chunk2 a h

theorem checkedStrongSixes3 : checkedStrongSixes 3 := p3All

end UnionClosedBoundary.NineMask
