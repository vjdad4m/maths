import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk0 : ∀ a ∈ [63, 95, 111, 119, 123, 159], profileCertificate (sixAnchorHigh 1 a) (oneOuterAllowed (sixAnchorHigh 1 a) true none) true (oneOuterStrongSixData 1 a).1 (oneOuterStrongSixData 1 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk1 : ∀ a ∈ [175, 183, 187, 207, 215, 219], profileCertificate (sixAnchorHigh 1 a) (oneOuterAllowed (sixAnchorHigh 1 a) true none) true (oneOuterStrongSixData 1 a).1 (oneOuterStrongSixData 1 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk2 : ∀ a ∈ [231, 235, 243, 380, 444, 476], profileCertificate (sixAnchorHigh 1 a) (oneOuterAllowed (sixAnchorHigh 1 a) true none) true (oneOuterStrongSixData 1 a).1 (oneOuterStrongSixData 1 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1Chunk3 : ∀ a ∈ [492, 500], profileCertificate (sixAnchorHigh 1 a) (oneOuterAllowed (sixAnchorHigh 1 a) true none) true (oneOuterStrongSixData 1 a).1 (oneOuterStrongSixData 1 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p1All : ∀ a ∈ oneUsefulSixes 1, profileCertificate (sixAnchorHigh 1 a) (oneOuterAllowed (sixAnchorHigh 1 a) true none) true (oneOuterStrongSixData 1 a).1 (oneOuterStrongSixData 1 a).2 := by
  have eq : oneUsefulSixes 1 = ([63, 95, 111, 119, 123, 159] ++ ([175, 183, 187, 207, 215, 219] ++ ([231, 235, 243, 380, 444, 476] ++ [492, 500]))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h
  · exact p1Chunk0 a h
  · exact p1Chunk1 a h
  · exact p1Chunk2 a h
  · exact p1Chunk3 a h

theorem checkedStrongSixes1 : checkedStrongSixes 1 := p1All

end UnionClosedBoundary.NineMask
