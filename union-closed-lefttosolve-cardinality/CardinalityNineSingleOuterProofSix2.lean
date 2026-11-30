import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p2Chunk0 : ∀ a ∈ [63, 95, 111, 119, 123, 159], profileCertificate (sixAnchorHigh 2 a) (oneOuterAllowed (sixAnchorHigh 2 a) true none) true (oneOuterStrongSixData 2 a).1 (oneOuterStrongSixData 2 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p2Chunk1 : ∀ a ∈ [175, 183, 187, 207, 215, 219], profileCertificate (sixAnchorHigh 2 a) (oneOuterAllowed (sixAnchorHigh 2 a) true none) true (oneOuterStrongSixData 2 a).1 (oneOuterStrongSixData 2 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p2Chunk2 : ∀ a ∈ [231, 235, 380, 444, 476, 492], profileCertificate (sixAnchorHigh 2 a) (oneOuterAllowed (sixAnchorHigh 2 a) true none) true (oneOuterStrongSixData 2 a).1 (oneOuterStrongSixData 2 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p2All : ∀ a ∈ oneUsefulSixes 2, profileCertificate (sixAnchorHigh 2 a) (oneOuterAllowed (sixAnchorHigh 2 a) true none) true (oneOuterStrongSixData 2 a).1 (oneOuterStrongSixData 2 a).2 := by
  have eq : oneUsefulSixes 2 = ([63, 95, 111, 119, 123, 159] ++ ([175, 183, 187, 207, 215, 219] ++ [231, 235, 380, 444, 476, 492])) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h
  · exact p2Chunk0 a h
  · exact p2Chunk1 a h
  · exact p2Chunk2 a h

theorem checkedStrongSixes2 : checkedStrongSixes 2 := p2All

end UnionClosedBoundary.NineMask
